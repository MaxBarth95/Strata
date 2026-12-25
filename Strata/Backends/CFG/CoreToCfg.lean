/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import Strata.Languages.Core
public import Strata.Transform.StructuredToUnstructured
public import Strata.Languages.Core.SMTEncoder
public import Strata.Languages.SMT.Encoder
public import Strata.Languages.SMT.Symbol
public import Lean.Data.Json

/-! # Strata Core as control-flow graphs with SMT-LIB formulas (`cfg-smt`)

Writes each procedure with a body, and each lemma, of a Strata Core program as one graph of the
`cfg-smt` format, which `docs/CfgExport.md` describes. A model checker reads the graphs without
knowing Strata.

Calls are replaced by the contracts of their callees (`callElim`, as in `strata verify`); the
assumption of the `ensures` of a callee with a body becomes an edge with `abstraction`. A
structured body is lowered to a control-flow graph by `Core.stmtsToCFG`, which turns loop
invariants into asserts at the loop head; the checks of a loop's measure are put into its body
before (`measuresToAsserts`), as in `strata verify`. A `cfg` body is used as it is, with the
invariants of a block as asserts at its start (`cfgInvariantsToAsserts`). Every command becomes
one edge.
`requires` is assumed at the start, `ensures` is checked at the end, and each `old g` is a
variable assigned `g` at the start. Formulas are encoded by the SMT encoder of `strata verify`,
with maps as SMT arrays.

The construction of a graph (`procedureGraph`, `lemmaGraph`) is separate from its encoding
(`encodeTerms`), so the first can be tested without SMT.

As `strata verify` fails only the obligations it cannot encode, an expression without an SMT
encoding makes only the edges that need it over-approximated (`Edge.approximate`), and an axiom
without one is left out with an edge at the start of each graph it holds in that says so.

Functions, types, datatypes, axioms and `distinct` declarations become SMT-LIB declarations and
axioms of the graphs, encoded by the encoder of `strata verify` in one context for the whole
program (`encodeTerms`, `renderProgram`). The phases after the export's own are those of
`strata verify` that keep loops (`phasesAfter`).

### Less precise than `strata verify`

A lambda inside a `cfg` body: `lambdaLift` does not take `cfg` bodies, so it has no SMT encoding
and the edges that need it are over-approximated, while symbolic execution reduces it.
-/

namespace CoreToCfg

open Core Lambda Imperative
open Strata (SourceRange)

public section

/-- Why a program was not exported. -/
inductive Failure where
  /-- Malformed or ill-typed input that the user can correct. -/
  | inputError (message : String)
  /-- A construct the export does not support yet. -/
  | knownLimitation (message : String)
  /-- A failure that indicates a bug of the export. -/
  | internalError (message : String)
  deriving Repr, Inhabited

def Failure.message : Failure → String
  | .inputError m | .knownLimitation m | .internalError m => m

/-! ## Graphs over Core expressions -/

/-- The formula of an `assume` edge. -/
inductive Formula where
  | tt
  | holds (e : Expression.Expr)
  | fails (e : Expression.Expr)

/-- What an edge does. -/
inductive Action where
  | assume (f : Formula)
  | assign (x : CoreIdent) (e : Expression.Expr)
  | havoc (xs : List CoreIdent)

structure Edge where
  src : String
  dst : String
  action : Action
  range : Option SourceRange := none
  /-- Why the edge allows more runs than the program, if it does. -/
  abstraction : Option String := none

/-- Where a checked property comes from (`kind` of an error location). -/
inductive CheckKind where
  | assert | requires | ensures | invariant | measure | lemma
  deriving Repr, BEq, Inhabited

def CheckKind.name : CheckKind → String
  | .assert => "assert" | .requires => "requires" | .ensures => "ensures"
  | .invariant => "invariant" | .measure => "measure" | .lemma => "lemma"

/-- An error location, or, with `cover`, a cover location: one that should be reachable. -/
structure ErrorLoc where
  id : String
  label : String
  kind : CheckKind
  range : Option SourceRange
  cover : Bool := false

/-- A graph whose formulas are still Core expressions. -/
structure Graph where
  name : String
  vars : List (CoreIdent × LMonoTy)
  initial : String
  /-- The locations that are not error locations, in order. -/
  locations : List String
  errors : List ErrorLoc
  edges : List Edge
  /-- The position of its declaration in the program: the axioms and `distinct` declarations
      before it hold in it. -/
  declIndex : Nat := 0
  /-- The variables of the graph that have no SMT encoding, with the reason. Every edge that
      reads one is over-approximated. -/
  dropped : List (CoreIdent × String) := []

/-- A fact a program declares: it holds in every graph of a later declaration. -/
inductive Fact where
  | axiom (e : Expression.Expr)
  | distinct (es : List Expression.Expr)

/-- Whether `g` has a cover location, which needs version 2 of the format. -/
def Graph.hasCover (g : Graph) : Bool := g.errors.any (·.cover)

/-! ## Source ranges -/

/-- The range of the first subexpression of `e`, in preorder, that was parsed from the source. -/
partial def exprRange? (e : Expression.Expr) : Option SourceRange :=
  let m := e.metadata
  if !m.isSynthesized && !m.range.isNone then some m.range else
  match e with
  | .abs _ _ _ b => exprRange? b
  | .quant _ _ _ _ tr b => exprRange? tr <|> exprRange? b
  | .app _ f a => exprRange? f <|> exprRange? a
  | .ite _ c t f => exprRange? c <|> exprRange? t <|> exprRange? f
  | .eq _ a b => exprRange? a <|> exprRange? b
  | _ => none

/-- The source range of metadata `md`, or else of the first of `es` that has one. -/
def rangeOf (md : MetaData Expression) (es : List Expression.Expr) : Option SourceRange :=
  ((getFileRange md).map (·.range)).filter (!·.isNone) <|> es.findSome? exprRange?

/-! ## Building a graph -/

structure BuildState where
  locations : Array String := #[]
  errors : Array ErrorLoc := #[]
  edges : Array Edge := #[]

abbrev BuildM := StateT BuildState (Except Failure)

def addLoc (l : String) : BuildM Unit :=
  modify fun s => { s with locations := s.locations.push l }

def addEdge (src dst : String) (action : Action) (range : Option SourceRange := none)
    (abstraction : Option String := none) : BuildM Unit :=
  modify fun s => { s with edges := s.edges.push { src, dst, action, range, abstraction } }

/-- The check of `e` at `src`: an edge with `(not e)` to a new error location, and, when `dst`
    is given, an edge with `true` to `dst`. -/
def addCheck (src : String) (dst : Option String) (label : String) (kind : CheckKind)
    (e : Expression.Expr) (range : Option SourceRange) (abstraction : Option String := none) :
    BuildM Unit := do
  let id := s!"error#{(← get).errors.size}"
  modify fun s => { s with errors := s.errors.push { id, label, kind, range } }
  addEdge src id (.assume (.fails e)) range abstraction
  if let some dst := dst then addEdge src dst (.assume .tt)

def limitation (what : String) : Failure :=
  .knownLimitation s!"{what} is not supported yet"

/-- Why a run through a check marked by lambda lifting (`Core.spuriousModelsMarker`,
    `Core.spuriousModelsField`) may not be one of the program: the check quantifies over a
    function type, and a solver's model may hold only some of its functions. `strata verify`
    reports such a check's counterexample as unknown. -/
def spuriousModelsReason : String :=
  "a model may hold only some of the functions of a function type (spurious models)"

/-- Why a run to a check that the string rewrite flags (`Core.StringsToSmt.unconstrainedFlag`)
    may not be one of the program: its query holds a value of a string type that no range
    constraint keeps within the encoding of its type, such as the result of an uninterpreted
    function or a term with no exact translation. `strata verify` reports such a check's
    counterexample as unknown. -/
def unconstrainedStringsReason : String :=
  "a string value may lie outside the encoding of its type (strings without range constraints)"

/-- The `abstraction` of the edge into a check with metadata `md`: set if the string rewrite
    flags the check (`unconstrainedStringsReason`). -/
def checkAbstraction (md : MetaData Expression) : Option String :=
  if Core.StringsToSmt.mdUnconstrained md then some unconstrainedStringsReason else none

/-- Why an assumption labelled `l` over-approximates, if it is a marker of an abstraction phase
    (`Core.isAbstractionMarker`): the postcondition assumptions of a call replaced by the contract
    of its callee, the corresponding assumption of a call to a callee without postconditions,
    and lambda lifting's marker of checks whose models may be spurious. -/
def abstractionOf (l : String) : Option String :=
  if l.startsWith Core.CallElim.callElimAssumePrefix ||
      l.startsWith Core.CallElim.callElimHavocPrefix then
    some "a call is replaced by the contract of the callee"
  else if l.startsWith Core.spuriousModelsLabel then some spuriousModelsReason
  else if Core.isAbstractionMarker l then some s!"over-approximation '{l}'"
  else none

/-- Label prefix of the asserts of the loop invariants of `cfg` bodies
    (`cfgInvariantsToAsserts`). -/
def cfgInvariantPrefix : String := "$__coreToCfgInv_"

/-- The label of a check for messages: without the prefix of a generated label that only says
    what the kind says. -/
def displayLabel (l : String) : String :=
  let strip (pfx : String) : Option String :=
    if l.startsWith pfx then some (l.drop pfx.length).toString else none
  (strip Core.CallElim.callElimAssertPrefix <|> strip cfgInvariantPrefix).getD l

/-- A new cover location, which no edge reaches yet. -/
def addCoverLocation (label : String) (range : Option SourceRange) : BuildM String := do
  let id := s!"cover#{(← get).errors.size}"
  modify fun s => { s with errors := s.errors.push { id, label, kind := .assert, range,
                                                     cover := true } }
  return id

/-- The cover of `e` at `src`: an edge with `e` to a new cover location, and an edge with `true`
    to `dst`. A run that reaches the cover location covers it. -/
def addCover (src dst : String) (label : String) (e : Expression.Expr)
    (range : Option SourceRange) (abstraction : Option String := none) : BuildM Unit := do
  let id ← addCoverLocation label range
  addEdge src id (.assume (.holds e)) range abstraction
  addEdge src dst (.assume .tt)

/-- The range of a cover `e` with metadata `md`. -/
def coverRange (e : Expression.Expr) (md : MetaData Expression) : Option SourceRange :=
  ((getFileRange md).map (·.range)).filter (!·.isNone) <|> exprRange? e

/-- Whether `md` is the metadata of a check of a loop's measure (`measuresToAsserts`). -/
def isMeasureCheck (md : MetaData Expression) : Bool :=
  md.isGeneratedBy InsertLoopInvAsserts.generatedMark

/-- The edges of command `c` from `src` to `dst`. `kindOf` gives the kind of an assert by its
    label, except that of a measure's check, which its metadata tells. -/
def addCommand (kindOf : String → CheckKind) (src dst : String) : Command → BuildM Unit
  | .call pname .. => throw (.internalError s!"the call of '{pname}' after call elimination")
  | .cmd c =>
    match c with
    | .init x _ .nondet md => addEdge src dst (.havoc [x]) (rangeOf md [])
    | .init x _ (.det e) md => addEdge src dst (.assign x e) (rangeOf md [e])
    | .set x .nondet md => addEdge src dst (.havoc [x]) (rangeOf md [])
    | .set x (.det e) md => addEdge src dst (.assign x e) (rangeOf md [e])
    | .assume l e md => addEdge src dst (.assume (.holds e)) (rangeOf md [e]) (abstractionOf l)
    | .assert l e md =>
      let kind := if isMeasureCheck md then .measure else kindOf l
      addCheck src dst (displayLabel l) kind e (rangeOf md [e]) (checkAbstraction md)
    | .cover l e md =>
      addCover src dst (displayLabel l) e (coverRange e md) (checkAbstraction md)

/-- The edges of a chain of commands from `first`: the location after the `i`-th command is
    `pfx#i`. Returns the location after the last command. -/
def addCommands (kindOf : String → CheckKind) (pfx first : String) (cs : List Command) : BuildM String := do
  let mut cur := first
  let mut i := 0
  for c in cs do
    i := i + 1
    let next := s!"{pfx}#{i}"
    addLoc next
    addCommand kindOf cur next c
    cur := next
  return cur

/-- The edges of the transfer of a block from `src`, where `exit` is the end of the body. -/
def addTransfer (exit src : String) : TransferCmd String Expression → BuildM Unit
  | .goto (.det e) lt lf md =>
    if lt == lf then addEdge src lt (.assume .tt)
    else do
      let range := rangeOf md [e]
      addEdge src lt (.assume (.holds e)) range
      addEdge src lf (.assume (.fails e)) range
  | .goto .nondet lt lf _ => do
    addEdge src lt (.assume .tt)
    if lt != lf then addEdge src lf (.assume .tt)
  | .finish _ => addEdge src exit (.assume .tt)

def Formula.isTrue : Formula → Bool
  | .tt => true
  | _ => false

/-- `g` without the locations whose only outgoing edge is an edge `true` to another location:
    each edge into such a location goes on to that location instead. The initial location
    stays. The graph has the same runs, up to these steps. -/
def contract (g : Graph) : Graph := Id.run do
  let mut g := g
  for l in g.locations do
    if l == g.initial then continue
    match g.edges.filter (·.src == l) with
    | [e] =>
      match e.action with
      | .assume f =>
        if f.isTrue && e.dst != l && e.abstraction.isNone then
          g := { g with
            locations := g.locations.erase l
            edges := (g.edges.filter (·.src != l)).map fun e' =>
              if e'.dst == l then { e' with dst := e.dst } else e' }
      | _ => pure ()
    | _ => pure ()
  return g

/-- The labels of the loop invariants in `ss`. -/
partial def invariantLabels (ss : Statements) : List String :=
  ss.flatMap fun
    | .block _ b _ => invariantLabels b
    | .ite _ t f _ => invariantLabels t ++ invariantLabels f
    | .loop _ _ is b _ => is.map (·.1) ++ invariantLabels b
    | _ => []

/-- The covers in `ss`, with their metadata. -/
partial def coversOf (ss : Statements) : List (String × Expression.Expr × MetaData Expression) :=
  ss.flatMap fun
    | .cmd (.cmd (.cover l e md)) => [(l, e, md)]
    | .block _ b _ => coversOf b
    | .ite _ t f _ => coversOf t ++ coversOf f
    | .loop _ _ _ b _ => coversOf b
    | _ => []

/-- The expressions of a command. -/
def commandExprs : Command → List Expression.Expr
  | .cmd c => c.readExprs
  | .call _ _ args _ => args.flatMap fun a => match a with
    | .inArg e => [e] | _ => []

/-- The variables a command initializes, with their types. -/
def commandInits : Command → List (CoreIdent × Expression.Ty)
  | .cmd (.init x ty _ _) => [(x, ty)]
  | _ => []

/-- The variables of a graph: `vs` in order, each name once, and the variables that have no SMT
    encoding, with the reason. The phases leave monomorphic types, so a polymorphic type is an
    internal error. A name with two types (as `stringsToSmt` can leave a variable of a type that
    holds strings) has no one sort, so it has no encoding. -/
def collectVars (owner : String) (vs : List (CoreIdent × Expression.Ty)) :
    Except Failure (List (CoreIdent × LMonoTy) × List (CoreIdent × String)) := do
  let mut acc : Array (CoreIdent × LMonoTy) := #[]
  let mut dropped : Array (CoreIdent × String) := #[]
  for (x, ty) in vs do
    let some mty := ty.toMonoType?
      | throw (.internalError s!"variable '{x.name}' of polymorphic type in '{owner}'")
    if dropped.any (·.1 == x) then continue
    match acc.find? (·.1 == x) with
    | some (_, mty') =>
      if mty' != mty then
        acc := acc.filter (·.1 != x)
        dropped := dropped.push (x, s!"it has two types, {Std.format mty'} and {Std.format mty}")
    | none => acc := acc.push (x, mty)
  return (acc.toList, dropped.toList)

/-- The free variables of `es` with their annotated types. -/
def freeVarsOf (es : List Expression.Expr) : List (CoreIdent × Expression.Ty) :=
  es.flatMap Expression.typedFvars

/-- `base`, with primes appended until it is none of the block labels `labels`. Then `base#i` is
    not the location after a command of a block either, as that is `l#i` for a label `l`. -/
partial def freshName (labels : List String) (base : String) : String :=
  if labels.contains base then freshName labels (base ++ "'") else base

/-- `cfg`, the lowering of a structured body, with the flag `stringsToSmt.unconstrained` on the
    checks of its loops' invariants (labelled `invs`, or generated) and measures. They are built
    after the string rewrite, which cannot flag them; `withLoopProbes` finds whether it would. -/
def markLoopChecks (invs : List String) (cfg : CFG String (DetBlock String Command Expression)) :
    CFG String (DetBlock String Command Expression) :=
  let isInvariant (l : String) : Bool :=
    invs.contains l || l.startsWith Imperative.StructuredToUnstructured.invariantPrefix
  { cfg with blocks := cfg.blocks.map fun (l, b) => (l, { b with cmds := b.cmds.map fun c =>
      match c with
      | .cmd (.assert al e md) =>
        if isInvariant al || isMeasureCheck md then
          .cmd (.assert al e (md.push { fld := .label Core.StringsToSmt.unconstrainedFlag,
                                        value := .switch true }))
        else c
      | c => c }) }

/-- `ss` with the checks of each loop's measure `m` in its body `b`, as `strata verify` puts them
    there: `m_old := m; assert !(m_old < 0); b; assert m < m_old`. So a measure may be negative
    where the loop is not entered or ends. `Core.stmtsToCFG` would check the bound at the loop head,
    before the loop condition. The state is the number of the next loop with a measure; the numbers
    `taken` are left out. The snapshots `m_old` are named under the prefix `mp`. -/
partial def measuresToAsserts (mp : String) (taken : Std.HashSet String) (ss : Statements) :
    StateM Nat Statements :=
  ss.mapM fun s => match s with
    | .block l b md => return .block l (← measuresToAsserts mp taken b) md
    | .ite c t f md =>
      return .ite c (← measuresToAsserts mp taken t) (← measuresToAsserts mp taken f) md
    | .loop g none is b md => return .loop g none is (← measuresToAsserts mp taken b) md
    | .loop g (some m) is b md => do
      let mut k ← get
      while taken.contains s!"loop_{k}" do k := k + 1
      set (k + 1)
      let n := s!"loop_{k}"
      -- The range of a check is that of the measure, not of the loop.
      let mmd : MetaData Expression := match exprRange? m with
        | some r => .ofSourceRange (((getFileRange md).map (·.file)).getD (.file "")) r
        | none => md
      let b ← measuresToAsserts mp taken b
      return .loop g none is (InsertLoopInvAsserts.measurePre mp n (some m) mmd ++ b ++
        InsertLoopInvAsserts.measurePost mp n (some m) mmd) md
    | s => return s

/-- `p` with `measuresToAsserts` applied to each structured body. The names of the snapshots and
    the labels of the checks are none of `p`'s. -/
def programMeasuresToAsserts (p : Program) : Program :=
  let names := p.internalNames
  let mp := InsertLoopInvAsserts.chosenPrefix p
  let taken := InsertLoopInvAsserts.avoidedLoopNums names mp p
  let decls := p.decls.mapM (m := StateM Nat) fun d => match d with
    | .proc q md => match q.body with
      | .structured ss o =>
        return .proc { q with body := .structured (← measuresToAsserts mp taken ss) o } md
      | _ => return d
    | d => return d
  { p with decls := (decls.run 0).1 }

/-- The graph of procedure `p`, or `none` when it has no body. -/
def procedureGraph (p : Procedure) (loopsUnconstrained : Bool := false) :
    Except Failure (Option Graph) := do
  let name := p.header.name.name
  -- `genOpaqueTypeParams` replaces type parameters by declared types.
  unless p.header.typeArgs.isEmpty do
    throw (.internalError s!"the polymorphic procedure '{name}'")
  -- The lowering of a structured body leaves out statements no run reaches, such as those after
  -- an `exit`. An unreachable `assert` holds, but an unreachable `cover` fails, so its cover
  -- location is kept, without an edge into it (`deadCovers`).
  let (cfg, invLabels, covers) ← match p.body with
    | .abstract => return none
    | .cfg cfg _ => pure (cfg, [], [])
    | .structured ss _ =>
      -- As the passive VC generator lowers a body: sibling declarations of one name, which may
      -- have different types, and duplicate block labels are renamed apart first, since the
      -- lowering flattens the scopes.
      let params := (p.header.inputs.toList ++ p.header.outputs.toList).map (·.1.name)
      match Core.PassiveVC.lowerStructured name params ss with
      | .ok cfg =>
        let invs := invariantLabels ss
        pure (if loopsUnconstrained then markLoopChecks invs cfg else cfg, invs, coversOf ss)
      | .error msg => throw (.inputError msg)
  let cmds := cfg.blocks.flatMap (·.2.cmds)
  -- The covers of the structured body that the lowering left out, one for each cover of a label
  -- that occurs more often in the body than in the lowered body.
  let deadCovers := (cmds.foldl (init := covers) fun cs c => match c with
    | .cmd (.cover l _ _) => match cs.findIdx? (·.1 == l) with
      | some i => cs.eraseIdx i
      | none => cs
    | _ => cs)
  -- Invariant asserts carry no source location: the kind comes from the label, the range from the
  -- expression.
  let kindOf (l : String) : CheckKind :=
    if invLabels.contains l || l.startsWith cfgInvariantPrefix ||
        l.startsWith Imperative.StructuredToUnstructured.invariantPrefix then .invariant
    else if l.startsWith Core.CallElim.callElimAssertPrefix then .requires
    else .assert
  let pres := p.spec.preconditions.toList
  let posts := p.spec.postconditions.toList.filter (·.2.attr == .Default)
  let specExprs := pres.map (·.2.expr) ++ posts.map (·.2.expr)
  let bodyExprs := cmds.flatMap commandExprs ++
    cfg.blocks.flatMap fun (_, b) => b.transfer.guards
  let fvs := freeVarsOf (specExprs ++ bodyExprs)
  -- `old g` for each input `g` that a formula mentions, assigned `g` at the start.
  let olds := p.header.inputs.toList.filterMap fun (g, ty) =>
    let o := CoreIdent.mkOld g.name
    if fvs.any (·.1 == o) then some (o, g, ty) else none
  let params := p.header.inputs.toList ++ p.header.getOutputOnlyParams.toList
  let (vars, dropped) ← collectVars name <|
    params.map (fun (x, ty) => (x, LTy.forAll [] ty)) ++
    olds.map (fun (o, _, ty) => (o, LTy.forAll [] ty)) ++
    cmds.flatMap commandInits ++ fvs
  -- The locations before and after the body, named apart from the blocks of a `cfg` body.
  let labels := cfg.blocks.map (·.1)
  let start := freshName labels "start"
  let exit := freshName labels "exit"
  let build : BuildM Unit := do
    addLoc start
    let prologue : List (Action × Option SourceRange) :=
      olds.map (fun (o, g, ty) => (.assign o (.read default g (some ty)), none)) ++
      pres.map fun (_, c) => (.assume (.holds c.expr), rangeOf c.md [c.expr])
    let mut cur := start
    let mut i := 0
    for (a, r) in prologue do
      i := i + 1
      let next := if i == prologue.length then cfg.entry else s!"{start}#{i}"
      if next != cfg.entry then addLoc next
      addEdge cur next a r
      cur := next
    if prologue.isEmpty then addEdge start cfg.entry (.assume .tt)
    for (l, b) in cfg.blocks do
      addLoc l
      let last ← addCommands kindOf l l b.cmds
      addTransfer exit last b.transfer
    addLoc exit
    for (l, c) in posts do
      addCheck exit none l .ensures c.expr (rangeOf c.md [c.expr]) (checkAbstraction c.md)
    for (l, e, md) in deadCovers do
      let _ ← addCoverLocation (displayLabel l) (coverRange e md)
  let ((), s) ← build.run {}
  return some <| contract { name, vars, dropped, initial := start,
                            locations := s.locations.toList, errors := s.errors.toList,
                            edges := s.edges.toList }

/-- The graph of a lemma: one edge from the start to an error location. A lemma that lambda
    lifting marks (`Core.spuriousModelsField`) has an edge `true` with `abstraction` before it. -/
def lemmaGraph (l : Lemma) (md : MetaData Expression) : Except Failure Graph := do
  unless l.typeArgs.isEmpty do throw (.internalError s!"the polymorphic lemma '{l.name}'")
  let (vars, dropped) ← collectVars l.name (freeVarsOf [l.e])
  let ((), s) ← (do
      addLoc "start"
      if (md.findElem Core.spuriousModelsField).isSome then
        addLoc "start#0"
        addEdge "start" "start#0" (.assume .tt) (rangeOf md [l.e]) (some spuriousModelsReason)
        addCheck "start#0" none l.name .lemma l.e (rangeOf md [l.e]) (checkAbstraction md)
      else
        addCheck "start" none l.name .lemma l.e (rangeOf md [l.e]) (checkAbstraction md) :
          BuildM Unit).run {}
  return { name := l.name, vars, dropped, initial := "start", locations := s.locations.toList,
           errors := s.errors.toList, edges := s.edges.toList }

/-- The graphs of a type-checked program, in the order of its declarations, and its axioms and
    `distinct` declarations, each with the position of its declaration. Types and functions
    are read from the program by `programEnv`. -/
def programGraphs (p : Program) (loopsUnconstrained : List String := []) :
    Except Failure (List Graph × List (Nat × Fact)) := do
  let p := programMeasuresToAsserts p
  let mut gs := #[]
  let mut facts := #[]
  for (d, i) in p.decls.zipIdx do
    match d with
    | .proc proc _ =>
      if let some g ← procedureGraph proc (loopsUnconstrained.contains proc.header.name.name) then
        gs := gs.push { g with declIndex := i }
    | .lemma l md => gs := gs.push { (← lemmaGraph l md) with declIndex := i }
    | .ax a _ => facts := facts.push (i, .axiom a.e)
    | .distinct _ es _ => facts := facts.push (i, .distinct es)
    | .type .. | .func .. | .recFuncBlock .. => pure ()
  return (gs.toList, facts.toList)

/-! ## Which definitions a check assumes

The equations of a recursive function are consistent only if it terminates, which its termination
lemmas check. `strata verify` puts in the query of a check only the definitions of the functions
that the check and its path condition reach, and a termination lemma does not mention the functions
whose termination it states (`Lemma.forallAbstractingCalls`), so a function that does not terminate
proves neither its own lemma nor a check that has nothing to do with it.

The axioms of a graph hold for all its checks, so the export makes the equations of each recursive
function `f` conditional on a Boolean constant, the guard of `f`: `guard_f => equation`. An edge
that assumes or checks a formula that depends on `f` assumes the guard too. For a check on whose
path no edge does, the guard can be false, and the equations say nothing. An assignment assumes no
guard, as `strata verify` leaves out a definition that nothing reads: what the assigned variable
depends on counts where the variable is read. The guard is a constant and not a variable of the
graph, so assumed there it gives the equations for the assignment too. -/

/-- The names of the functions `e` applies. -/
partial def opsOf (e : Expression.Expr) : List String :=
  match e with
  | .op _ n _ => [n.name]
  | .abs _ _ _ b => opsOf b
  | .quant _ _ _ _ tr b => opsOf tr ++ opsOf b
  | .app _ f a => opsOf f ++ opsOf a
  | .ite _ c t f => opsOf c ++ opsOf t ++ opsOf f
  | .eq _ a b => opsOf a ++ opsOf b
  | _ => []

/-- Where the export's own expressions come from. -/
def synthLoc : ExprSourceLoc := ExprSourceLoc.synthesized "coreToCfg"

/-- Prefix of the names of the guards. -/
def guardPrefix : String := "$__def" ++ Core.NameMangling.monoDelim

/-- The guards of a program. Sets of guards are bit masks: bit `i` is the `i`-th of `guards`. -/
structure DefGuards where
  /-- The guards, as expressions. -/
  guards : Array Expression.Expr := #[]
  /-- The names of the guards. -/
  names : List String := []
  /-- For each function of the program, the guards of the functions it reaches. -/
  reached : Std.HashMap String Nat := {}

/-- The guards of the functions `ops` and of those they reach. -/
def DefGuards.ofOps (G : DefGuards) (ops : List String) : Nat :=
  ops.foldl (fun m o => m ||| G.reached.getD o 0) 0

/-- The guards of the set `mask`. -/
def DefGuards.toList (G : DefGuards) (mask : Nat) : List Expression.Expr :=
  (List.range G.guards.size).filterMap fun i => if mask.testBit i then G.guards[i]? else none

/-- The functions that the definition of `f` applies, as a check that applies `f` gets it: its axioms
    and its body. The body of a recursive function with equations is left out, as the encoder leaves
    it out (`resolveOnePendingFnDef`). That of one without equations counts, since `encodeTerms`
    unfolds its calls. -/
def refsOf (f : Function) : List String :=
  ((if f.isRecursive && !f.axioms.isEmpty then [] else f.body.toList) ++ f.axioms).flatMap opsOf
    |>.eraseDups

/-- `p` with the equations of each recursive function conditional on its guard, which is declared
    before its block, and the guards. `taken` are the names a guard must not have. -/
def withDefGuards (p : Program) (taken : Std.HashSet String) : Program × DefGuards := Id.run do
  let mut taken := taken
  let mut decls := #[]
  let mut guards := #[]
  let mut names := #[]
  let mut reached : Std.HashMap String Nat := {}
  -- The functions of the program with the functions their definitions apply.
  let mut refs : Array (String × List String) := #[]
  for d in p.decls do
    match d with
    | .func f _ =>
      refs := refs.push (f.name.name, refsOf f)
      decls := decls.push d
    | .recFuncBlock fs md =>
      let mut fs' := #[]
      for f in fs do
        refs := refs.push (f.name.name, refsOf f)
        if f.axioms.isEmpty then
          fs' := fs'.push f
        else
          let name := Strata.Name.freshName taken (guardPrefix ++ f.name.name)
          taken := taken.insert name
          let guard : Expression.Expr := .op synthLoc ⟨name, ()⟩ (some .bool)
          reached := reached.insert f.name.name (1 <<< guards.size)
          guards := guards.push guard
          names := names.push name
          decls := decls.push (.func (Core.Function.const ⟨name, ()⟩ LMonoTy.bool) .empty)
          let eqs := f.axioms.map fun ax => LExpr.mkApp synthLoc Core.boolImpliesOp [guard, ax]
          fs' := fs'.push { f with axioms := eqs }
      decls := decls.push (.recFuncBlock fs'.toList md)
    | d => decls := decls.push d
  if guards.isEmpty then return (p, {})
  -- Each round adds a guard to a function or is the last.
  let mut changed := true
  let mut fuel := refs.size * guards.size + 1
  while changed && fuel > 0 do
    changed := false
    fuel := fuel - 1
    for (f, ops) in refs do
      let old := reached.getD f 0
      let new := ops.foldl (fun m o => m ||| reached.getD o 0) old
      if new != old then
        reached := reached.insert f new
        changed := true
  return ({ p with decls := decls.toList }, { guards, names := names.toList, reached })

/-- The names of the variables `e` reads. -/
def readsOf (e : Expression.Expr) : List String :=
  ((Lambda.LExpr.freeVars e).map (·.1)).map (fun (x : CoreIdent) => x.name) |>.eraseDups

/-- For each location of `g`, the guards that the values of the variables there may depend on: those
    of the functions the assigned terms apply, and those the variables they read depend on. Where
    runs meet, a variable depends on what it depends on in any of them. -/
def guardsOfVars (G : DefGuards) (g : Graph) : Std.HashMap String (Std.HashMap String Nat) :=
  Id.run do
  let edges : Array (Edge × Option (String × Nat × List String)) := g.edges.toArray.map fun e =>
    (e, match e.action with
      | .assign x t =>
        some (x.name, G.ofOps (opsOf t), readsOf t)
      | _ => none)
  -- Without an assignment that applies a guarded function no variable depends on one.
  if edges.all fun (_, a) => a.all (·.2.1 == 0) then return {}
  let mut at_ : Std.HashMap String (Std.HashMap String Nat) := {}
  let mut changed := true
  -- Terminates: each round but the last adds a guard to a variable at a location.
  let mut fuel := (g.locations.length + g.errors.length) * g.vars.length * G.guards.size + 1
  while changed && fuel > 0 do
    changed := false
    fuel := fuel - 1
    for (e, a) in edges do
      let src := at_.getD e.src {}
      let out := match e.action, a with
        | .assign .., some (x, own, reads) =>
          let m := reads.foldl (fun m y => m ||| src.getD y 0) own
          if m == 0 then src.erase x else src.insert x m
        | .havoc xs, _ => xs.foldl (fun s (x : CoreIdent) => s.erase x.name) src
        | _, _ => src
      if out.isEmpty then continue
      let mut dst := at_.getD e.dst {}
      let mut grown := false
      for (x, m) in out do
        let old := dst.getD x 0
        if old ||| m != old then
          dst := dst.insert x (old ||| m)
          grown := true
      if grown then
        at_ := at_.insert e.dst dst
        changed := true
  return at_

/-- `g` with the guards of the functions that each assumed or checked formula depends on assumed by
    its edge, except those of `known`, which are axioms of `g`. -/
def Graph.withGuards (G : DefGuards) (known : Nat) (g : Graph) : Graph :=
  if G.guards.isEmpty then g else
  let vars := guardsOfVars G g
  let guardsOf (e : Edge) (t : Expression.Expr) : List Expression.Expr :=
    let here := vars.getD e.src {}
    let m := (readsOf t).foldl (fun m x => m ||| here.getD x 0) (G.ofOps (opsOf t))
    G.toList (m ^^^ (m &&& known))
  let conj (ds : List Expression.Expr) (t : Expression.Expr) : Expression.Expr :=
    ds.foldr (fun d t => LExpr.mkApp synthLoc Core.boolAndOp [d, t]) t
  let impl (ds : List Expression.Expr) (t : Expression.Expr) : Expression.Expr :=
    ds.foldr (fun d t => LExpr.mkApp synthLoc Core.boolImpliesOp [d, t]) t
  { g with edges := g.edges.map fun e => match e.action with
      | .assume (.holds t) => { e with action := .assume (.holds (conj (guardsOf e t) t)) }
      -- `not (guards => t)`: the guards hold and `t` does not.
      | .assume (.fails t) => { e with action := .assume (.fails (impl (guardsOf e t) t)) }
      | _ => e }

/-- The graphs and facts of a program with the guards `G`: each edge assumes the guards its formula
    depends on, and the guards a fact depends on hold wherever the fact does. -/
def withGuards (G : DefGuards) (gs : List Graph) (facts : List (Nat × Fact)) :
    List Graph × List (Nat × Fact) := Id.run do
  if G.guards.isEmpty then return (gs, facts)
  -- Each guard once, with the first fact that depends on it.
  let mut out := #[]
  let mut known := 0
  let mut knownFrom : Array (Nat × Nat) := #[]
  for (i, f) in facts do
    out := out.push (i, f)
    let ops := match f with | .axiom e => opsOf e | .distinct es => es.flatMap opsOf
    let m := G.ofOps ops
    let new := m ^^^ (m &&& known)
    if new != 0 then
      out := out ++ (G.toList new).toArray.map fun d => (i, Fact.axiom d)
      known := known ||| new
      knownFrom := knownFrom.push (i, new)
  let gs := gs.map fun g => g.withGuards G <| knownFrom.foldl (init := 0) fun m (i, new) =>
    if i < g.declIndex then m ||| new else m
  return (gs, out.toList)

/-- The environment of `p`: the functions of `factory`, and the datatypes and functions `p`
    declares, as symbolic evaluation builds it for `strata verify`. `factory` is the factory the
    phases leave: the built-in functions, with the monomorphic copies `monomorphizeFunctions`
    made of the polymorphic ones. -/
def programEnv (factory : @Lambda.Factory CoreLParams) (p : Program) : Except Failure Core.Env :=
  let E : Core.Env :=
    { Core.Env.init with exprEnv := Core.Env.init.exprEnv.setFactory factory, program := p }
  (p.decls.foldlM (init := E) fun (E : Core.Env) (d : Decl) => match d with
    | .type (.data d) _ => E.addMutualDatatype d
    | .func f _ => E.addFactoryFunc f.toLFunc
    | .recFuncBlock fs _ =>
      fs.foldlM (fun (E : Core.Env) f => E.addFactoryFunc (LFuncDefined.toLFunc f)) E
    | _ => pure E).mapError fun e => .inputError (toString e)

/-! ## Rendering -/

/-- `s` as a JSON string. -/
def q (s : String) : String := (Lean.Json.str s).compress

def rangeJson (fm : Lean.FileMap) (r : SourceRange) : String :=
  let s := fm.toPosition r.start
  let e := fm.toPosition r.stop
  s!"\{\"startLine\": {s.line}, \"startColumn\": {s.column + 1}, \
     \"endLine\": {e.line}, \"endColumn\": {e.column + 1}}"

/-- A JSON array of `items`, one per line, at indentation `ind`. -/
def jsonLines (ind : String) (items : List String) : String :=
  if items.isEmpty then "[]"
  else "[\n" ++ ",\n".intercalate (items.map (ind ++ "  " ++ ·)) ++ "\n" ++ ind ++ "]"

/-! ## Encoding -/

/-- `name` as an SMT-LIB symbol, quoted if needed. -/
def symbol (name : String) : String := Strata.SMT.Symbol.toSMTString name

/-- `e` with each unannotated read of a variable of `vars` annotated with its type. The
    lowering reads the variables it introduces for nondeterministic guards without
    annotations. -/
partial def annotate (vars : List (CoreIdent × LMonoTy)) (e : Expression.Expr) :
    Expression.Expr :=
  match e with
  | .read m x none => .read m x (vars.lookup x)
  | .abs m n ty b => .abs m n ty (annotate vars b)
  | .quant m k n ty tr b => .quant m k n ty (annotate vars tr) (annotate vars b)
  | .app m f a => .app m (annotate vars f) (annotate vars a)
  | .ite m c t f => .ite m (annotate vars c) (annotate vars t) (annotate vars f)
  | .eq m a b => .eq m (annotate vars a) (annotate vars b)
  | e => e

def formulaExprs : Formula → List Expression.Expr
  | .tt => [] | .holds e | .fails e => [e]

def actionExprs : Action → List Expression.Expr
  | .assume f => formulaExprs f
  | .assign _ e => [e]
  | .havoc _ => []

/-- The SMT terms of a graph: the functions of its variables and the terms of its edges, in
    the order `actionExprs` gives them. -/
structure EncodedGraph where
  ufs : List Strata.SMT.UF
  terms : List Strata.SMT.Term

/-- The SMT-LIB commands of `text`, each on one line, without comments. A command may span
    several lines of `text`, as a `declare-datatype` does; its line breaks become spaces. -/
def declLines (text : String) : List String := Id.run do
  let mut out : Array String := #[]
  let mut cur := ""
  let mut depth := 0
  -- Inside a string literal, a quoted symbol `|...|`, or a comment.
  let mut inString := false
  let mut inQuoted := false
  let mut inComment := false
  for c in text.toList do
    if inComment then
      if c == '\n' then inComment := false
      continue
    if inString then
      cur := cur.push c
      if c == '"' then inString := false
      continue
    if inQuoted then
      cur := cur.push c
      if c == '|' then inQuoted := false
      continue
    if c == ';' then inComment := true; continue
    if c.isWhitespace then
      -- Whitespace between tokens becomes one space; none is kept outside a command.
      if depth > 0 && !cur.endsWith " " then cur := cur.push ' '
      continue
    cur := cur.push c
    if c == '"' then inString := true
    else if c == '|' then inQuoted := true
    else if c == '(' then depth := depth + 1
    else if c == ')' then
      depth := depth - 1
      if depth == 0 then
        out := out.push cur
        cur := ""
  return out.toList

/-- The first line of an error message of the encoder, which may add the expression and further
    detail on later lines. -/
def firstLine (msg : Std.Format) : String :=
  ((toString msg).splitOn "\n").headD "" |>.trimAscii.toString

/-- `e` over-approximated because what it does has no SMT encoding, for the reason `why`: an
    `assume` becomes `true` and an `assign` a `havoc`, and the edge gets an `abstraction`. -/
def Edge.approximate (e : Edge) (why : String) : Edge :=
  let action : Action := match e.action with
    | .assign x _ => .havoc [x]
    | .assume _ => .assume .tt
    | .havoc xs => .havoc xs
  { e with action, abstraction := some (match e.abstraction with
      | some a => s!"{a}; {why}"
      | none => why) }

/-- `e` with the `abstraction` `why` added: its action stays, but it may allow runs the program
    does not have. -/
def Edge.markAbstraction (e : Edge) (why : String) : Edge :=
  { e with abstraction := some (match e.abstraction with
      | some a => s!"{a}; {why}"
      | none => why) }

/-- `e` without the variables of `dropped`, which are not variables of its graph: an `assign` to
    one becomes `true`, and a `havoc` of one leaves it out. Every read of such a variable makes its
    edge over-approximated, so what it holds does not matter. -/
def Edge.withoutVars (dropped : List (CoreIdent × String)) (e : Edge) : Edge :=
  let isDropped (x : CoreIdent) := dropped.any (·.1 == x)
  match e.action with
  | .assign x _ => if isDropped x then { e with action := .assume .tt } else e
  | .havoc xs =>
    let ys := xs.filter (!isDropped ·)
    { e with action := if ys.isEmpty then .assume .tt else .havoc ys }
  | .assume _ => e

/-- The functions of `E` that the SMT encoding leaves without a definition although the program
    defines them, as `strata verify` does: a recursive function with a body and no axioms (its
    per-constructor axioms, when it has them, carry its definition). `strata verify` decides a call
    of one only when its evaluator unfolds it, on arguments that are values. -/
def undefinedFns (E : Core.Env) : List String :=
  (E.factory.toArray.filter fun f => f.isRecursive && f.body.isSome && f.axioms.isEmpty).toList.map
    (·.name.name)

/-- The functions whose meaning in the SMT encoding depends on one of `undefined`: those, the
    program's functions whose bodies apply one, and the program's functions applied by an axiom
    (of a function, or a fact of `facts`) that applies one. An edge that applies none of them
    means what it means in the program. -/
def dependentFns (E : Core.Env) (p : Program) (undefined : List String)
    (facts : List Expression.Expr) : List String := Id.run do
  let own : List String := p.decls.flatMap fun d => match d with
    | .func f _ => [f.name.name]
    | .recFuncBlock fs _ => fs.map (·.name.name)
    | _ => []
  let fns := E.factory.toArray.toList.filter (own.contains ·.name.name)
  let axioms := facts ++ fns.flatMap (·.axioms)
  let mut dep := undefined
  -- Each round adds a function or stops.
  let mut fuel := own.length + 1
  while fuel > 0 do
    fuel := fuel - 1
    let hits (e : Expression.Expr) := (opsOf e).any dep.contains
    let fromBodies := fns.filterMap fun f => match f.body with
      | some b => if hits b then some f.name.name else none
      | none => none
    let fromAxioms := (axioms.filter hits).flatMap fun e => (opsOf e).filter own.contains
    let next := (fromBodies ++ fromAxioms).filter (!dep.contains ·)
    if next.isEmpty then break
    dep := dep ++ next.eraseDups
  return dep

/-- A graph and the SMT terms of its variables and edges, encoded as `encodeTerms` does. -/
structure EncodedGraphOf where
  graph : Graph
  encoded : EncodedGraph

open Strata.SMT in
/-- Encodes the graphs `gs` and the facts `facts` of a program with environment `E`, in one SMT
    context, as `strata verify` encodes an obligation: the context starts with the datatypes of
    `E`, and the definitions of the functions the terms use are resolved from `E`'s factory.

    As `strata verify` fails only the obligations it cannot encode, an expression without an SMT
    encoding fails only what needs it: a variable without one is left out of its graph, an edge
    whose expressions have none (or read such a variable) is over-approximated (`Edge.approximate`),
    and a fact without one is left out and reported with the reason. Returns each graph with the
    terms of its variables and edges, each fact's term or why it has none, and the final context.
    It fails only if the definitions of the functions the terms use cannot be encoded.
    `guards` names the guards (`DefGuards`), which no edge is marked for. -/
def encodeTerms (E : Core.Env) (p : Program) (gs : List Graph) (facts : List (Nat × Fact))
    (guards : List String := []) :
    Except Std.Format
      (List EncodedGraphOf × List (Nat × Fact × Except String Term) × Core.SMT.Context) := do
  let factory := E.factory
  -- A call of a function the encoding leaves undefined is unfolded in edges, where
  -- `strata verify`'s evaluator unfolds it; an edge that still depends on one over-approximates
  -- the program. Axioms are not unfolded, as in `strata verify`: unfolded, an axiom such as
  -- `f(3) == 7` would become `false` and every check would hold.
  let undefined := undefinedFns E
  let unfold (e : Expression.Expr) : Expression.Expr :=
    if (opsOf e).any undefined.contains then E.exprEval e else e
  let dependent := (dependentFns E p undefined (facts.flatMap fun (_, f) => match f with
    | .axiom e => [e] | .distinct es => es)).filter (!guards.contains ·)
  let mut ctx : Core.SMT.Context :=
    { Core.SMT.Context.default with datatypes := .ofFactory E.datatypes, useArrayTheory := true }
  let mut pending : Core.SMT.PendingFnQueue := {}
  -- The datatypes an encoding uses, and the definitions of the functions it calls, must be
  -- encodable too; `strata verify` encodes both for each obligation. A definition is encoded
  -- here only to check it: all of them are encoded once at the end.
  let checked {α : Type} (r : Except Std.Format ((α × Core.SMT.PendingFnQueue) × Core.SMT.Context)) :
      Except Std.Format ((α × Core.SMT.PendingFnQueue) × Core.SMT.Context) := do
    let ((a, p), c) ← r
    let c' ← processPendingFnDefs factory c p
    Core.validateDatatypesForSMT c'.datatypes.factory c'.seenDatatypes c'.useArrayTheory
    return ((a, p), c)
  let mut out := #[]
  for g in gs do
    let mut ufs := #[]
    let mut vars := #[]
    let mut dropped := g.dropped
    for (x, ty) in g.vars do
      match checked ((fvarToUF x ty ctx).map fun (uf, c) => ((uf, pending), c)) with
      | .ok ((uf, _), ctx') =>
        -- A variable whose sort would be an array indexed by an array is encoded as a function
        -- of arguments, which a variable of a graph cannot be.
        unless uf.args.isEmpty do
          dropped := dropped ++ [(x, s!"its type {Std.format ty} would be an array indexed by an \
            array, which is encoded as a function of {uf.args.length} arguments")]
          continue
        ufs := ufs.push uf
        vars := vars.push (x, ty)
        ctx := ctx'
      | .error e => dropped := dropped ++ [(x, firstLine e)]
    let mut edges := #[]
    let mut terms := #[]
    for e0 in g.edges do
      let e := e0.withoutVars dropped
      let es := (actionExprs e.action).map (unfold ∘ annotate g.vars)
      let e := match (es.flatMap opsOf).find? dependent.contains with
        | some f => e.markAbstraction s!"it applies '{f}', which depends on a recursive \
            function without an SMT definition (strata verify unfolds one only on values)"
        | none => e
      let reads := es.flatMap fun x => (Lambda.LExpr.freeVars x).map (·.1)
      match dropped.find? (reads.contains ·.1) with
      | some (x, why) =>
        edges := edges.push (e.approximate s!"variable '{x.name}' has no SMT encoding: {why}")
      | none =>
        match checked ((toSMTTerms factory es ctx pending).map fun (ts, c, p) => ((ts, p), c)) with
        | .ok ((ts, pending'), ctx') =>
          edges := edges.push e
          terms := terms ++ ts
          ctx := ctx'
          pending := pending'
        | .error err => edges := edges.push (e.approximate s!"no SMT encoding: {firstLine err}")
    out := out.push { graph := { g with vars := vars.toList, dropped, edges := edges.toList },
                      encoded := { ufs := ufs.toList, terms := terms.toList } }
  let mut factTerms := #[]
  for (i, f) in facts do
    let r := match f with
      | .axiom e => Core.SMT.encodeAssumptionItem factory e ctx pending
      | .distinct es => Core.SMT.encodeDistinctItem factory es ctx pending
    match checked (r.map fun (t, c, p) => ((t, p), c)) with
    | .ok ((t, pending'), ctx') =>
      factTerms := factTerms.push (i, f, .ok t)
      ctx := ctx'
      pending := pending'
    | .error err => factTerms := factTerms.push (i, f, .error (firstLine err))
  let ctxEnd ← processPendingFnDefs factory ctx pending
  Core.validateDatatypesForSMT ctxEnd.datatypes.factory ctxEnd.seenDatatypes ctxEnd.useArrayTheory
  return (out.toList, factTerms.toList, ctxEnd)

open Strata.SMT in
/-- The SMT-LIB text of a program's encoding: its declarations (sorts, datatypes, and the
    functions in `ctx` other than the variables `vars`), the axioms of its functions, the facts
    `factTerms`, and for each graph the names and sorts of its variables and its terms. The
    declarations are encoded once, and each graph from the encoder state they leave, so that a
    function has one name in every graph. A variable gets a name of its own, which a later
    graph may reuse. -/
def renderProgram (ctx : Core.SMT.Context) (vars : Std.HashSet UF) (factTerms : List Term)
    (gs : List EncodedGraph) :
    IO (Except String (List String × List String × List String ×
      List (List String × List String × List String))) := do
  let declare : EncoderM (List String × List String) := do
    Core.SMT.writeSortsAndDatatypes ctx
    let _ ← (ctx.ufs.toArray.filter (!vars.contains ·)).mapM Encoder.encodeUF
    let _ ← ctx.ifs.toArray.mapM Encoder.encodeFunctionDef
    let axms ← ctx.axms.toList.mapM fun t => do Solver.termToSMTString (← Encoder.encodeTerm t)
    let facts ← factTerms.mapM fun t => do Solver.termToSMTString (← Encoder.encodeTerm t)
    return (axms, facts)
  -- Testers are written `(_ is C)`, as SMT-LIB 2.6 does, not as the solvers' `is-C`.
  let (r, text, solverState) ← Solver.recordToString ((declare.run EncoderState.init).run)
    { indexedTesters := true }
  match r with
  | .error e => return .error s!"{repr e}"
  | .ok ((axms, facts), encState) =>
  let mut decls := declLines text
  let mut out := #[]
  for g in gs do
    -- The variables' declarations are not declarations of the document: each graph declares
    -- its variables in `variables`.
    let declareVars : EncoderM (List String × List String) := do
      let names ← g.ufs.mapM Encoder.encodeUF
      let sorts ← g.ufs.mapM fun uf => Solver.typeToSMTString uf.out
      return (names.map Symbol.toSMTString, sorts)
    let (r, _, solverState') ← Solver.recordToString ((declareVars.run encState).run) solverState
    match r with
    | .error e => return .error s!"{repr e}"
    | .ok ((names, sorts), encState') =>
    let encodeAll : EncoderM (List String) :=
      g.terms.mapM fun t => do Solver.termToSMTString (← Encoder.encodeTerm t)
    let (r, text, _) ← Solver.recordToString ((encodeAll.run encState').run) solverState'
    match r with
    | .error e => return .error s!"{repr e}"
    | .ok (terms, _) =>
      for d in declLines text do unless decls.contains d do decls := decls ++ [d]
      out := out.push (names, sorts, terms)
  return .ok (decls, axms, facts, out.toList)

/-- The graph `g` as a JSON object at indentation `ind`, given the names and sorts of its
    variables, the SMT-LIB text of its terms, and its axioms. -/
def graphJson (fm : Lean.FileMap) (ind : String) (g : Graph) (names sorts strs : List String)
    (axioms : List String) : String := Id.run do
  let nameOf (x : CoreIdent) : String :=
    match (g.vars.zip names).find? (·.1.1 == x) with
    | some (_, n) => n
    | none => symbol x.name
  -- Render the edges, taking the terms in the order `actionExprs` gave them.
  let mut rest := strs
  let mut edges := #[]
  for e in g.edges do
    let n := (actionExprs e.action).length
    let mine := rest.take n
    rest := rest.drop n
    let body := match e.action, mine with
      | .assume .tt, _ => s!"\"assume\": \"true\""
      | .assume (.holds _), [t] => s!"\"assume\": {q t}"
      | .assume (.fails _), [t] => s!"\"assume\": {q s!"(not {t})"}"
      | .assign x _, [t] => s!"\"assign\": \{\"variable\": {q (nameOf x)}, \"term\": {q t}}"
      | .havoc xs, _ => s!"\"havoc\": [{", ".intercalate (xs.map (q ∘ nameOf))}]"
      | _, _ => "\"assume\": \"false\""
    let range := match e.range with
      | some r => s!", \"range\": {rangeJson fm r}"
      | none => ""
    let abstraction := match e.abstraction with
      | some a => s!", \"abstraction\": {q a}"
      | none => ""
    edges := edges.push s!"\{\"from\": {q e.src}, \"to\": {q e.dst}, {body}{range}{abstraction}}"
  let loopHeads := findLoopHeads g
  let locs := g.locations.map (fun l =>
      if loopHeads.contains l then s!"\{\"id\": {q l}, \"loopHead\": true}"
      else s!"\{\"id\": {q l}}") ++
    g.errors.map fun er =>
      let range := match er.range with
        | some r => s!", \"range\": {rangeJson fm r}"
        | none => ""
      if er.cover then s!"\{\"id\": {q er.id}, \"cover\": \{\"label\": {q er.label}{range}}}"
      else s!"\{\"id\": {q er.id}, \"error\": \{\"label\": {q er.label}, \
         \"kind\": {q er.kind.name}{range}}}"
  let vars := (names.zip sorts).map fun (n, s) => s!"\{\"name\": {q n}, \"sort\": {q s}}"
  let i2 := ind ++ "  "
  return "{\n" ++
    s!"{i2}\"name\": {q g.name},\n" ++
    s!"{i2}\"variables\": {jsonLines i2 vars},\n" ++
    s!"{i2}\"axioms\": {jsonLines i2 (axioms.map q)},\n" ++
    s!"{i2}\"initial\": {q g.initial},\n" ++
    s!"{i2}\"locations\": {jsonLines i2 locs},\n" ++
    s!"{i2}\"edges\": {jsonLines i2 edges.toList}\n" ++
    ind ++ "}"
where
  /-- The targets of back edges of a depth-first search from the initial location. -/
  findLoopHeads (g : Graph) : List String := Id.run do
    let succs (l : String) := g.edges.filterMap fun e => if e.src == l then some e.dst else none
    let mut heads : List String := []
    let mut done : Std.HashSet String := {}
    let mut onStack : Std.HashSet String := {}
    -- Explicit stack of (location, successors left to visit).
    let mut stack : List (String × List String) := [(g.initial, succs g.initial)]
    onStack := onStack.insert g.initial
    -- Each step removes a successor from a frame or pops a frame.
    let mut fuel := 2 * (g.edges.length + g.locations.length + g.errors.length) + 2
    while fuel > 0 do
      fuel := fuel - 1
      match stack with
      | [] => break
      | (l, []) :: rest =>
        stack := rest
        onStack := onStack.erase l
        done := done.insert l
      | (l, s :: ss) :: rest =>
        stack := (l, ss) :: rest
        if onStack.contains s then
          unless heads.contains s do heads := heads ++ [s]
        else if !done.contains s then
          stack := (s, succs s) :: stack
          onStack := onStack.insert s
    return heads

/-! ## Whole programs -/

/-- The `cfg-smt` document of the graphs `gs` of a program with environment `E` and facts
    `facts`. -/
def render (fm : Lean.FileMap) (source : String) (E : Core.Env) (p : Program) (gs : List Graph)
    (facts : List (Nat × Fact)) (guards : List String := []) : IO (Except Failure String) := do
  let (encoded, factTerms, ctx) ← match encodeTerms E p gs facts guards with
    | .ok r => pure r
    | .error e => return .error (.knownLimitation s!"SMT encoding: {e}")
  let vars : Std.HashSet Strata.SMT.UF :=
    encoded.foldl (init := {}) fun s g => s.insertMany g.encoded.ufs
  let okFacts := factTerms.filterMap fun (i, _, r) => match r with
    | .ok t => some (i, t)
    | .error _ => none
  let (decls, axms, factStrs, rendered) ←
    match ← renderProgram ctx vars (okFacts.map (·.2)) (encoded.map (·.encoded)) with
    | .ok r => pure r
    | .error e => return .error (.internalError s!"SMT-LIB rendering: {e}")
  let graphs := (encoded.zip rendered).map fun (eg, (names, sorts, strs)) =>
    let g := withoutFacts eg.graph (factTerms.filterMap fun (i, f, r) => match r with
      | .error why => if i < eg.graph.declIndex then some (f, why) else none
      | .ok _ => none)
    -- The axioms of the functions, then the facts declared before the graph's declaration.
    let axioms := axms ++ ((okFacts.zip factStrs).filter (·.1.1 < g.declIndex)).map (·.2)
    graphJson fm "    " g names sorts strs axioms
  return .ok <| "{\n" ++
    "  \"format\": \"cfg-smt\",\n" ++
    -- The lowest version that can express the file: version 2 adds cover locations.
    s!"  \"version\": {if gs.any (·.hasCover) then 2 else 1},\n" ++
    s!"  \"source\": {q source},\n" ++
    s!"  \"declarations\": {jsonLines "  " (decls.map q)},\n" ++
    s!"  \"graphs\": {jsonLines "  " graphs}\n" ++
    "}\n"
where
  /-- `g` when the facts `left` that hold in it have no SMT encoding and are not among its
      axioms: it has more runs than the program, so it starts with an edge with `abstraction`
      for each of them. These edges come first and have no terms. -/
  withoutFacts (g : Graph) (left : List (Fact × String)) : Graph := Id.run do
    let mut g := g
    for (f, why) in left.reverse do
      let es := match f with | .axiom e => [e] | .distinct es => es
      let what := match f with | .axiom _ => "an axiom" | .distinct _ => "a distinct declaration"
      let l := freshName (g.locations ++ g.errors.map (·.id)) s!"{g.initial}'"
      g := { g with
        initial := l
        locations := l :: g.locations
        edges := { src := l, dst := g.initial, action := .assume .tt, range := es.head?.bind exprRange?,
                   abstraction := some s!"{what} that holds here has no SMT encoding: {why}" }
                 :: g.edges }
    return g

/-- The phases run before the export, as in `strata verify`: type checking, and call
    elimination, which replaces each call by the contract of its callee. -/
def phasesBefore : List Core.PipelinePhase :=
  [Strata.Core.passTypeCheck Core.VerifyOptions.quiet, Strata.Core.passEraseAscriptions,
   Strata.Core.passCallElim]

/-- The phases of `strata verify` run after `cfgInvariantsToAsserts` that keep loops: the checks
    of the preconditions of built-in operations such as `int.safeDiv` (`precondElim`), and the
    phases that make the program first-order and monomorphic, so that the SMT encoder takes it.
    `betaReducePhases`, `lambdaLiftPhases`, `stringPhases` and `separateVarNames` follow. -/
def phasesAfter : List Core.PipelinePhase :=
  [Strata.Core.passTermCheck, Strata.Core.passPrecondElim, Strata.Core.passSeqTotalize,
   Strata.Core.passGenOpaqueTypeParams, Strata.Core.passMonomorphizeFunctions,
   Strata.Core.passRecursiveAxioms]

/-- The phases that remove lambdas and strings of other dialects. `betaReduce` and `stringsToSmt`
    rewrite `cfg` bodies too; `lambdaLift` does not take them, so it runs with them set aside
    (`withCfgBodiesAside`). A lambda left in a `cfg` body has no SMT encoding, so the edges that
    need it are over-approximated. -/
def betaReducePhases : List Core.PipelinePhase := [Strata.Core.passBetaReduce]
def lambdaLiftPhases : List Core.PipelinePhase := [Strata.Core.passLambdaLift]
def stringPhases : List Core.PipelinePhase := [Strata.Core.passStringsToSmt]

/-- `run` applied to `p` with each `cfg` body set aside: the procedure is given to `run` without
    a body, and gets its body back afterwards. So `run` rewrites functions, contracts and
    structured bodies, but not `cfg` bodies. -/
def withCfgBodiesAside {ε σ : Type} (p : Program)
    (run : Program → IO (Except ε (Program × σ))) : IO (Except ε (Program × σ)) := do
  let aside : List (String × Procedure.Body) := p.decls.filterMap fun d => match d with
    | .proc q _ => match q.body with
      | .cfg .. => some (q.header.name.name, q.body)
      | _ => none
    | _ => none
  if aside.isEmpty then return ← run p
  let stripped := { p with decls := p.decls.map fun d => match d with
    | .proc q md =>
      if aside.any (·.1 == q.header.name.name) then .proc { q with body := .abstract } md else d
    | d => d }
  match ← run stripped with
  | .error e => return .error e
  | .ok (p', st) =>
    return .ok ({ p' with decls := p'.decls.map fun d => match d with
      | .proc q md => match aside.lookup q.header.name.name with
        | some body => .proc { q with body } md
        | none => d
      | d => d }, st)

/-- The labels of the blocks of `cfg` reachable from its entry. -/
def reachableBlocks (cfg : CFG String (DetBlock String Command Expression)) :
    Std.HashSet String := Id.run do
  let succs (l : String) : List String := match cfg.blocks.lookup l with
    | some b => match b.transfer with
      | .goto _ lt lf _ => [lt, lf]
      | .finish _ => []
    | none => []
  let mut seen : Std.HashSet String := {}
  let mut todo := [cfg.entry]
  -- Each block is expanded at most once.
  let mut fuel := cfg.blocks.length + 1
  while fuel > 0 do
    fuel := fuel - 1
    match todo with
    | [] => break
    | _ =>
      let next := todo.filter (!seen.contains ·)
      seen := seen.insertMany next
      todo := next.flatMap succs
  return seen

/-- `p` with the loop invariants of each `cfg` body, `@[loopInvariant = (e)]` on a block, as
    asserts at the start of the block, labelled `cfgInvariantPrefix ++ "<block>_<i>"`. The loop
    stays: the invariant is checked whenever the block is entered. `precondElim` refuses a block
    with a loop invariant, and then checks the asserts like any other. -/
def cfgInvariantsToAsserts (p : Program) : Except Failure Program := do
  let decls ← p.decls.mapM fun d => match d with
    | .proc proc md =>
      match proc.body with
      | .cfg cfg o => do
        let reachable := reachableBlocks cfg
        let blocks ← cfg.blocks.mapM fun (l, b) => do
          -- `strata verify --vcgen symexec` never enters an unreachable block, so it accepts one
          -- whose invariants are not expressions. Such invariants are left out: no run checks
          -- them.
          let invs ← match CFGLoopElim.loopInvariants proc.header.name.name l b with
            | .ok invs => pure invs
            | .error msg => if reachable.contains l then throw (.inputError msg) else pure []
          let asserts : List Command := invs.zipIdx.map fun (e, i) =>
            let md' := match exprRange? e, e.metadata.uri with
              | some r, some u => MetaData.ofSourceRange u r
              | _, _ => b.md
            .cmd (.assert s!"{cfgInvariantPrefix}{l}_{i}" e md')
          pure (l, { b with
            cmds := asserts ++ b.cmds
            md := b.md.eraseAllElems (.label MetaData.loopInvariantKey) })
        pure (Decl.proc { proc with body := .cfg { cfg with blocks } o } md)
      | _ => pure d
    | d => pure d
  return { p with decls }

/-! ## Range axioms of string results

The string rewrite writes a string of another carrier as an SMT-LIB string and keeps a value
within its encoding only where a binder introduces it, and `strata verify` reports a check that
reads the result of a function with no body of such a type as unknown. Every result of such a
function is a string of its carrier, so the export states that its encoding is in range, as an
axiom of the function, and only the checks the rewrite flags for another reason are marked. -/

/-- The functions of `p` with no body whose result is a string the rewrite encodes, with its
    carrier. -/
def stringResultFns (p : Program) : List (String × Strata.Str.Carrier) :=
  p.decls.filterMap fun d => match d with
    | .func f _ =>
      match f.body, Core.StringsToSmt.carrierOfTy? f.output with
      | none, some .smt | none, none | some _, _ => none
      | none, some c => some (f.name.name, c)
    | _ => none

/-- `p` with each function of `fns` given the empty string as its body: a program in which the
    results of those functions are encodings, for the string rewrite's flags only. -/
def withEmptyResults (p : Program) (fns : List (String × Strata.Str.Carrier)) : Program :=
  { p with decls := p.decls.map fun d => match d with
    | .func f md => match fns.lookup f.name.name with
      | some c => .func { f with body := some (.const synthLoc
          (.strConst c (Strata.Str.StrOf.empty c))) } md
      | none => d
    | d => d }

/-- `md` without the flag `stringsToSmt.unconstrained`. -/
def unflag (md : MetaData Expression) : MetaData Expression :=
  md.eraseAllElems (.label Core.StringsToSmt.unconstrainedFlag)

/-- Whether each assert and cover of `cs` carries the flag, in order. -/
def cmdFlags (cs : List Command) : List Bool :=
  cs.filterMap fun
    | .cmd (.assert _ _ md) | .cmd (.cover _ _ md) => some (Core.StringsToSmt.mdUnconstrained md)
    | _ => none

/-- Whether each assert and cover of `ss` carries the flag, in order. -/
partial def stmtFlags (ss : Statements) : List Bool :=
  ss.flatMap fun
    | .cmd c => cmdFlags [c]
    | .block _ b _ => stmtFlags b
    | .ite _ t f _ => stmtFlags t ++ stmtFlags f
    | .loop _ _ _ b _ => stmtFlags b
    | _ => []

/-- The next flag to keep; with none left, keep it. -/
def nextFlag : StateM (List Bool) Bool :=
  modifyGet fun | b :: bs => (b, bs) | [] => (true, [])

def cmdUnflag (c : Command) : StateM (List Bool) Command :=
  match c with
  | .cmd (.assert l e md) => do
    return .cmd (.assert l e (if ← nextFlag then md else unflag md))
  | .cmd (.cover l e md) => do
    return .cmd (.cover l e (if ← nextFlag then md else unflag md))
  | c => pure c

/-- `ss` with the flag removed from each assert and cover whose flag in the state is false. -/
partial def stmtsUnflag (ss : Statements) : StateM (List Bool) Statements :=
  ss.mapM fun s => match s with
    | .cmd c => return .cmd (← cmdUnflag c)
    | .block l b md => return .block l (← stmtsUnflag b) md
    | .ite c t f md => do
      let t ← stmtsUnflag t
      return .ite c t (← stmtsUnflag f) md
    | .loop g m is b md => return .loop g m is (← stmtsUnflag b) md
    | s => pure s

/-- `q` keeping the flag only on the checks that carry it in `q'`, the same procedure rewritten
    with the results of the functions of `stringResultFns` in range. Where the two differ in
    shape, `q` is kept as it is. -/
def procUnflag (q q' : Procedure) : Procedure :=
  let posts := q.spec.postconditions.map fun (l, c) =>
    match q'.spec.postconditions.toList.lookup l with
    | some c' => if Core.StringsToSmt.mdUnconstrained c'.md then (l, c) else (l, { c with md := unflag c.md })
    | none => (l, c)
  let body := match q.body, q'.body with
    | .structured ss o, .structured ss' _ =>
      let fs := stmtFlags ss'
      if fs.length == (stmtFlags ss).length then .structured ((stmtsUnflag ss).run' fs) o
      else q.body
    | .cfg cfg o, .cfg cfg' _ =>
      if cfg.blocks.map (·.1) != cfg'.blocks.map (·.1) then q.body
      else
        let blocks := (cfg.blocks.zip cfg'.blocks).map fun ((l, b), (_, b')) =>
          let fs := cmdFlags b'.cmds
          if fs.length == (cmdFlags b.cmds).length then (l, { b with cmds := (b.cmds.mapM cmdUnflag).run' fs })
          else (l, b)
        .cfg { cfg with blocks } o
    | b, _ => b
  { q with spec := { q.spec with postconditions := posts }, body }

/-- `p` keeping the flag only where `p'`, the same program rewritten with the results of the
    functions of `stringResultFns` in range, has it. -/
def programUnflag (p p' : Program) : Program :=
  if p.decls.length != p'.decls.length then p else
  { p with decls := (p.decls.zip p'.decls).map fun (d, d') => match d, d' with
    | .proc q md, .proc q' _ => .proc (procUnflag q q') md
    | .lemma l md, .lemma _ md' =>
      .lemma l (if Core.StringsToSmt.mdUnconstrained md' then md else unflag md)
    | d, _ => d }

/-- The label of the assertions `withLoopProbes` adds. -/
def loopProbeLabel : String := "$__coreToCfgLoopProbe"

/-- `ss` with an `assert true` (`loopProbeLabel`) at the start of the body of each loop with an
    invariant or a measure. The string rewrite flags it when anything of the loop, its invariants
    and measure included, or the path into it reaches a value no range constraint does: as it
    would flag those checks, which are built only after it. -/
partial def withLoopProbes (ss : Statements) : Statements :=
  ss.map fun s => match s with
    | .block l b md => .block l (withLoopProbes b) md
    | .ite c t f md => .ite c (withLoopProbes t) (withLoopProbes f) md
    | .loop g m is b md =>
      let b := withLoopProbes b
      if is.isEmpty && m.isNone then .loop g m is b md
      else .loop g m is (.cmd (.cmd (.assert loopProbeLabel (.const synthLoc (.boolConst true)) md))
        :: b) md
    | s => s

/-- `ss` without the assertions `withLoopProbes` added, and whether one of them is flagged. -/
partial def takeLoopProbes (ss : Statements) : Statements × Bool :=
  ss.foldr (init := ([], false)) fun s (rest, flagged) => match s with
    | .cmd (.cmd (.assert l _ md)) =>
      if l == loopProbeLabel then (rest, flagged || Core.StringsToSmt.mdUnconstrained md)
      else (s :: rest, flagged)
    | .block l b md => let (b, f) := takeLoopProbes b; (.block l b md :: rest, flagged || f)
    | .ite c t e md =>
      let (t, f1) := takeLoopProbes t
      let (e, f2) := takeLoopProbes e
      (.ite c t e md :: rest, flagged || f1 || f2)
    | .loop g m is b md => let (b, f) := takeLoopProbes b; (.loop g m is b md :: rest, flagged || f)
    | s => (s :: rest, flagged)

/-- `p` with `withLoopProbes` applied to each structured body. -/
def programWithLoopProbes (p : Program) : Program :=
  { p with decls := p.decls.map fun d => match d with
    | .proc q md => match q.body with
      | .structured ss o => .proc { q with body := .structured (withLoopProbes ss) o } md
      | _ => d
    | d => d }

/-- `p` without the assertions `withLoopProbes` added, and the procedures where one is flagged. -/
def programTakeLoopProbes (p : Program) : Program × List String := Id.run do
  let mut flagged := []
  let mut decls := #[]
  for d in p.decls do
    match d with
    | .proc q md => match q.body with
      | .structured ss o =>
        let (ss, f) := takeLoopProbes ss
        if f then flagged := flagged ++ [q.header.name.name]
        decls := decls.push (.proc { q with body := .structured ss o } md)
      | _ => decls := decls.push d
    | d => decls := decls.push d
  return ({ p with decls := decls.toList }, flagged)

/-- The axiom that every result of the rewritten function `f`, whose source result is a string
    of carrier `c`, is an encoding: `∀ x̄. C(f(x̄))`, with `f(x̄)` as its trigger. -/
def rangeAxiom (f : Function) (c : Strata.Str.Carrier) : Except String (Option Expression.Expr) := do
  let m := synthLoc
  let tys := f.inputs.map (·.2)
  let n := tys.length
  let fty := tys.foldr (fun t acc => LMonoTy.arrow t acc) f.output
  let op : Expression.Expr := .op m f.name (some fty)
  let call := (List.range n).foldl (fun acc i => .app m acc (.bvar m (n - 1 - i))) op
  let some cst ← Core.StringsToSmt.constraint? m c call | return none
  return some <| (tys.zipIdx.reverse).foldl (init := cst) fun body (t, i) =>
    .quant m .all s!"x{i}" (some t) (if i + 1 == n then call else LExpr.noTrigger m) body

/-- `p`, rewritten, with the range axiom of each function of `fns` (`rangeAxiom`). A function
    whose axiom cannot be built is left as it is. -/
def withRangeAxioms (p : Program) (fns : List (String × Strata.Str.Carrier)) : Program :=
  { p with decls := p.decls.map fun d => match d with
    | .func f md => match fns.lookup f.name.name, f.body with
      | some c, none => match rangeAxiom f c with
        | .ok (some ax) => .func { f with axioms := f.axioms ++ [ax] } md
        | _ => d
      | _, _ => d
    | d => d }

/-- The `cfg-smt` document of the Core program `pgm`, read from `source` with input context
    `ictx`. With `heapApi`, the program may use the heap API, which is elaborated to ordinary
    Core as for `strata verify --heap-api on`. -/
def exportProgram (pgm : StrataDDM.Program) (ictx : Lean.Parser.InputContext)
    (source : String) (heapApi : Bool := false) : IO (Except Failure String) := do
  let program ← match Strata.strataProgramToCore pgm ictx (heapApi := heapApi) with
    | .error msg => return .error (.inputError msg)
    | .ok p => pure p
  let errorOf (e : Strata.Message) : Failure :=
    .inputError (toString (e.format (some ictx.fileMap)))
  -- The phases look up the preconditions of built-in operations in the factory of the state.
  let initState := { Core.Transform.CoreTransformState.emp with factory := Core.Factory }
  let before ← (Core.runTransforms program phasesBefore initState).toBaseIO
  let (program, state) ← match before with
    | .ok r => pure r
    | .error e => return .error (errorOf e)
  let program ← match cfgInvariantsToAsserts program with
    | .ok p => pure p
    | .error e => return .error e
  let (program, state) ← match ← (Core.runTransforms program phasesAfter state).toBaseIO with
    | .ok r => pure r
    | .error e => return .error (errorOf e)
  let (program, state) ← match ← (Core.runTransforms program betaReducePhases state).toBaseIO with
    | .ok r => pure r
    | .error e => return .error (errorOf e)
  let lifted ← withCfgBodiesAside program fun p =>
    (Core.runTransforms p lambdaLiftPhases state).toBaseIO
  let (program, state) ← match lifted with
    | .ok r => pure r
    | .error e => return .error (errorOf e)
  let beforeStrings := programWithLoopProbes program
  let (program, state') ← match ← (Core.runTransforms beforeStrings stringPhases state).toBaseIO with
    | .ok r => pure r
    | .error e => return .error (errorOf e)
  -- The results of functions with no body of an encoded string type are in range: their axioms
  -- say so, and their checks keep the rewrite's flag only if they have it with those results in
  -- range (rewritten again for the flags only).
  let strFns := stringResultFns beforeStrings
  let program ← if strFns.isEmpty then pure program else do
    match ← (Core.runTransforms (withEmptyResults beforeStrings strFns) stringPhases
        state).toBaseIO with
    | .ok (p', _) => pure (withRangeAxioms (programUnflag program p') strFns)
    | .error _ => pure program
  let state := state'
  let (program, loopsUnconstrained) := programTakeLoopProbes program
  let (program, state) ←
    match ← (Core.runTransforms program [Strata.Core.passSeparateVarNames] state).toBaseIO with
    | .ok r => pure r
    | .error e => return .error (errorOf e)
  let taken := Std.HashSet.ofList (program.takenNamesAndFuncs ++
    state.factory.toArray.toList.map (·.name.name))
  let (program, G) := withDefGuards program taken
  let E ← match programEnv state.factory program with
    | .ok E => pure E
    | .error e => return .error e
  match programGraphs program loopsUnconstrained with
  | .error e => return .error e
  | .ok (gs, facts) =>
    let (gs, facts) := withGuards G gs facts
    render ictx.fileMap source E program gs facts G.names

end -- public section

end CoreToCfg
