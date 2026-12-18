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
invariants and measures into asserts at the loop head; a `cfg` body is used as it is, with the
invariants of a block as asserts at its start (`cfgInvariantsToAsserts`). Every command becomes
one edge.
`requires` is assumed at the start, `ensures` is checked at the end, and each `old g` is a
variable assigned `g` at the start. Formulas are encoded by the SMT encoder of `strata verify`,
with maps as SMT arrays.

The construction of a graph (`procedureGraph`, `lemmaGraph`) is separate from its encoding
(`encodeGraph`), so the first can be tested without SMT.

### Not supported yet

Type declarations, axioms, `distinct`, functions, polymorphic procedures and lemmas, `cover`,
and variables of a type other than `bool`, `int`, `real`, bitvectors and `Map`s of these. Each
is rejected as a known limitation that names it, rather than dropped.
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

structure ErrorLoc where
  id : String
  label : String
  kind : CheckKind
  range : Option SourceRange

/-- A graph whose formulas are still Core expressions. -/
structure Graph where
  name : String
  vars : List (CoreIdent × LMonoTy)
  initial : String
  /-- The locations that are not error locations, in order. -/
  locations : List String
  errors : List ErrorLoc
  edges : List Edge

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
    (e : Expression.Expr) (range : Option SourceRange) : BuildM Unit := do
  let id := s!"error#{(← get).errors.size}"
  modify fun s => { s with errors := s.errors.push { id, label, kind, range } }
  addEdge src id (.assume (.fails e)) range
  if let some dst := dst then addEdge src dst (.assume .tt)

def limitation (what : String) : Failure :=
  .knownLimitation s!"{what} is not supported yet"

/-- Why an assumption labelled `l` over-approximates, if it is a marker of an abstraction phase
    (`Core.isAbstractionMarker`): the postcondition assumptions of a call replaced by the contract
    of its callee, and the corresponding assumption of a call to a callee without
    postconditions. -/
def abstractionOf (l : String) : Option String :=
  if l.startsWith Core.CallElim.callElimAssumePrefix ||
      l.startsWith Core.CallElim.callElimHavocPrefix then
    some "a call is replaced by the contract of the callee"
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

/-- The edges of command `c` from `src` to `dst`. `kindOf` gives the kind of an assert by its
    label, and `rangeOfAssert` its range when its metadata has none. -/
def addCommand (kindOf : String → CheckKind)
    (rangeOfAssert : String → Expression.Expr → Option SourceRange)
    (src dst : String) : Command → BuildM Unit
  | .call pname .. => throw (limitation s!"the call of '{pname}'")
  | .cmd c =>
    match c with
    | .init x _ .nondet md => addEdge src dst (.havoc [x]) (rangeOf md [])
    | .init x _ (.det e) md => addEdge src dst (.assign x e) (rangeOf md [e])
    | .set x .nondet md => addEdge src dst (.havoc [x]) (rangeOf md [])
    | .set x (.det e) md => addEdge src dst (.assign x e) (rangeOf md [e])
    | .assume l e md => addEdge src dst (.assume (.holds e)) (rangeOf md [e]) (abstractionOf l)
    | .assert l e md =>
      let range := ((getFileRange md).map (·.range)).filter (!·.isNone) <|> rangeOfAssert l e
      addCheck src dst (displayLabel l) (kindOf l) e range
    | .cover l _ _ => throw (limitation s!"'cover' ('{l}')")

/-- The edges of a chain of commands from `first`: the location after the `i`-th command is
    `pfx#i`. Returns the location after the last command. -/
def addCommands (kindOf : String → CheckKind)
    (rangeOfAssert : String → Expression.Expr → Option SourceRange)
    (pfx first : String) (cs : List Command) : BuildM String := do
  let mut cur := first
  let mut i := 0
  for c in cs do
    i := i + 1
    let next := s!"{pfx}#{i}"
    addLoc next
    addCommand kindOf rangeOfAssert cur next c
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

/-- The expressions of a command. -/
def commandExprs : Command → List Expression.Expr
  | .cmd c => c.readExprs
  | .call _ _ args _ => args.flatMap fun a => match a with
    | .inArg e => [e] | _ => []

/-- The variables a command initializes, with their types. -/
def commandInits : Command → List (CoreIdent × Expression.Ty)
  | .cmd (.init x ty _ _) => [(x, ty)]
  | _ => []

/-- Whether values of `ty` are supported: `bool`, `int`, `real`, bitvectors, and `Map`s of these. -/
partial def supportedTy : LMonoTy → Bool
  | .tcons "bool" [] | .tcons "int" [] | .tcons "real" [] | .bitvec _ => true
  | .tcons "Map" [k, v] => supportedTy k && supportedTy v
  | _ => false

/-- The variables of a graph: `vs` in order, each name once. Fails if a name has two types or a
    type that is not supported. -/
def collectVars (owner : String) (vs : List (CoreIdent × Expression.Ty)) :
    Except Failure (List (CoreIdent × LMonoTy)) := do
  let mut acc : Array (CoreIdent × LMonoTy) := #[]
  for (x, ty) in vs do
    let some mty := ty.toMonoType?
      | throw (limitation s!"variable '{x.name}' of polymorphic type in '{owner}'")
    match acc.find? (·.1 == x) with
    | some (_, mty') =>
      if mty' != mty then
        throw (limitation
          s!"variable '{x.name}' with two types ({Std.format mty'} and {Std.format mty}) \
             in '{owner}'")
    | none =>
      unless supportedTy mty do
        throw (limitation s!"type '{Std.format mty}' (variable '{x.name}' in '{owner}')")
      acc := acc.push (x, mty)
  return acc.toList

/-- The free variables of `es` with their annotated types. -/
def freeVarsOf (es : List Expression.Expr) : List (CoreIdent × Expression.Ty) :=
  es.flatMap Expression.typedFvars

def measureLbPrefix : String := "measure_lb_"
def measureDecreasePrefix : String := "measure_decrease_"

/-- The graph of procedure `p`, or `none` when it has no body. -/
def procedureGraph (p : Procedure) : Except Failure (Option Graph) := do
  let name := p.header.name.name
  unless p.header.typeArgs.isEmpty do
    throw (limitation s!"the polymorphic procedure '{name}'")
  let (cfg, invLabels) ← match p.body with
    | .abstract => return none
    | .cfg cfg _ => pure (cfg, [])
    | .structured ss _ =>
      if let some msg := Core.StructuredToUnstructured.shapeError? name ss then
        throw (.inputError msg)
      match Core.stmtsToCFG ss with
      | some cfg => pure (cfg, invariantLabels ss)
      | none => throw (.internalError s!"a call in procedure '{name}' after call elimination")
  let cmds := cfg.blocks.flatMap (·.2.cmds)
  -- Invariant asserts carry no source location; measure asserts carry a generated label and no
  -- source location. The kind comes from the label, the range from the expression.
  let measureRanges : List (String × SourceRange) := cmds.filterMap fun
    | .cmd (.assert l e _) =>
      if l.startsWith measureDecreasePrefix then
        (exprRange? e).map ((l.drop measureDecreasePrefix.length).toString, ·)
      else none
    | _ => none
  let kindOf (l : String) : CheckKind :=
    if invLabels.contains l || l.startsWith cfgInvariantPrefix ||
        l.startsWith Imperative.StructuredToUnstructured.invariantPrefix then .invariant
    else if l.startsWith measureLbPrefix || l.startsWith measureDecreasePrefix then .measure
    else if l.startsWith Core.CallElim.callElimAssertPrefix then .requires
    else .assert
  let rangeOfAssert (l : String) (e : Expression.Expr) : Option SourceRange :=
    if l.startsWith measureLbPrefix then
      measureRanges.lookup (l.drop measureLbPrefix.length).toString
    else exprRange? e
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
  let vars ← collectVars name <|
    params.map (fun (x, ty) => (x, LTy.forAll [] ty)) ++
    olds.map (fun (o, _, ty) => (o, LTy.forAll [] ty)) ++
    cmds.flatMap commandInits ++ fvs
  let build : BuildM Unit := do
    addLoc "start"
    let prologue : List (Action × Option SourceRange) :=
      olds.map (fun (o, g, ty) => (.assign o (.read default g (some ty)), none)) ++
      pres.map fun (_, c) => (.assume (.holds c.expr), rangeOf c.md [c.expr])
    let mut cur := "start"
    let mut i := 0
    for (a, r) in prologue do
      i := i + 1
      let next := if i == prologue.length then cfg.entry else s!"start#{i}"
      if next != cfg.entry then addLoc next
      addEdge cur next a r
      cur := next
    if prologue.isEmpty then addEdge "start" cfg.entry (.assume .tt)
    for (l, b) in cfg.blocks do
      addLoc l
      let last ← addCommands kindOf rangeOfAssert l l b.cmds
      addTransfer "exit" last b.transfer
    addLoc "exit"
    for (l, c) in posts do
      addCheck "exit" none l .ensures c.expr (rangeOf c.md [c.expr])
  let ((), s) ← build.run {}
  return some <| contract { name, vars, initial := "start", locations := s.locations.toList,
                            errors := s.errors.toList, edges := s.edges.toList }

/-- The graph of a lemma: one edge from the start to an error location. -/
def lemmaGraph (l : Lemma) (md : MetaData Expression) : Except Failure Graph := do
  unless l.typeArgs.isEmpty do throw (limitation s!"the polymorphic lemma '{l.name}'")
  let vars ← collectVars l.name (freeVarsOf [l.e])
  let ((), s) ← (do
      addLoc "start"
      addCheck "start" none l.name .lemma l.e (rangeOf md [l.e]) : BuildM Unit).run {}
  return { name := l.name, vars, initial := "start", locations := s.locations.toList,
           errors := s.errors.toList, edges := s.edges.toList }

/-- The graphs of a type-checked program, in the order of its declarations. -/
def programGraphs (p : Program) : Except Failure (List Graph) := do
  let mut gs := #[]
  for d in p.decls do
    match d with
    | .proc proc _ => if let some g ← procedureGraph proc then gs := gs.push g
    | .lemma l md => gs := gs.push (← lemmaGraph l md)
    | .type .. => throw (limitation s!"the type declaration '{d.name.name}'")
    | .ax .. => throw (limitation s!"the axiom '{d.name.name}'")
    | .distinct .. => throw (limitation s!"the distinct declaration '{d.name.name}'")
    | .func .. | .recFuncBlock .. => throw (limitation s!"the function '{d.name.name}'")
  return gs.toList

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

open Strata.SMT in
/-- The SMT-LIB text of `ts` and of the sorts of the variable functions `ufs`, with the names
    `ufs` get, in one encoder state, so that a variable has one name everywhere. Also returns
    the declarations the terms need beyond the variables. -/
def renderTerms (ufs : List UF) (ts : List Term) :
    IO (Except String (List String × List String × List String × List String)) := do
  let declareVars : EncoderM (List String × List String) := do
    let names ← ufs.mapM Encoder.encodeUF
    let sorts ← ufs.mapM fun uf => Solver.typeToSMTString uf.out
    return (names.map Symbol.toSMTString, sorts)
  let (r1, _, solverState) ← Solver.recordToString ((declareVars.run EncoderState.init).run)
  match r1 with
  | .error e => return .error s!"{repr e}"
  | .ok ((names, sorts), encState) =>
  let encodeAll : EncoderM (List String) :=
    ts.mapM fun t => do Solver.termToSMTString (← Encoder.encodeTerm t)
  let (r2, text, _) ← Solver.recordToString ((encodeAll.run encState).run) solverState
  match r2 with
  | .error e => return .error s!"{repr e}"
  | .ok (strs, _) =>
    let decls := (text.splitOn "\n").filter fun l => !l.isEmpty && !l.startsWith ";"
    return .ok (names, sorts, strs, decls)

/-- `e` with each unannotated read of a variable of `vars` annotated with its type. The
    lowering reads the variables it introduces (loop measures, nondeterministic guards) without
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

/-- The graph `g` as a JSON object at indentation `ind`, and the declarations its formulas
    need. -/
def encodeGraph (fm : Lean.FileMap) (ind : String) (g : Graph) :
    IO (Except Failure (String × List String)) := do
  let ctx0 : SMT.Context := { SMT.Context.default with useArrayTheory := true }
  let enc : Except Std.Format (List Strata.SMT.UF × List Strata.SMT.Term × SMT.Context) := do
    let mut ctx := ctx0
    let mut ufs := #[]
    for (x, ty) in g.vars do
      let (uf, ctx') ← fvarToUF x ty ctx
      ufs := ufs.push uf
      ctx := ctx'
    let (ts, ctxEnd, pending) ←
      toSMTTerms Core.Factory
        ((g.edges.flatMap (actionExprs ·.action)).map (annotate g.vars)) ctx {}
    unless pending.size == 0 do throw f!"function definitions"
    return (ufs.toList, ts, ctxEnd)
  let (ufs, ts, ctx) ← match enc with
    | .ok r => pure r
    | .error e => return .error (.knownLimitation s!"SMT encoding of '{g.name}': {e}")
  let extra := ctx.ufs.toList.filter (!ufs.contains ·)
  unless extra.isEmpty && ctx.ifs.size == 0 && ctx.axms.size == 0 && ctx.sorts.size == 0 do
    return .error (limitation
      s!"encoding '{g.name}' with the functions {extra.map (·.id)} and {ctx.axms.size} axioms")
  let (names, sorts, strs, decls) ← match ← renderTerms ufs ts with
    | .ok r => pure r
    | .error e => return .error (.internalError s!"SMT-LIB rendering of '{g.name}': {e}")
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
      s!"\{\"id\": {q er.id}, \"error\": \{\"label\": {q er.label}, \
         \"kind\": {q er.kind.name}{range}}}"
  let vars := (names.zip sorts).map fun (n, s) => s!"\{\"name\": {q n}, \"sort\": {q s}}"
  let i2 := ind ++ "  "
  let json := "{\n" ++
    s!"{i2}\"name\": {q g.name},\n" ++
    s!"{i2}\"variables\": {jsonLines i2 vars},\n" ++
    s!"{i2}\"axioms\": [],\n" ++
    s!"{i2}\"initial\": {q g.initial},\n" ++
    s!"{i2}\"locations\": {jsonLines i2 locs},\n" ++
    s!"{i2}\"edges\": {jsonLines i2 edges.toList}\n" ++
    ind ++ "}"
  return .ok (json, decls)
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

/-- The `cfg-smt` document of the graphs `gs`. -/
def render (fm : Lean.FileMap) (source : String) (gs : List Graph) :
    IO (Except Failure String) := do
  let mut graphs := #[]
  let mut decls : Array String := #[]
  for g in gs do
    match ← encodeGraph fm "    " g with
    | .error e => return .error e
    | .ok (json, ds) =>
      graphs := graphs.push json
      for d in ds do unless decls.contains d do decls := decls.push d
  return .ok <| "{\n" ++
    "  \"format\": \"cfg-smt\",\n" ++
    "  \"version\": 1,\n" ++
    s!"  \"source\": {q source},\n" ++
    s!"  \"declarations\": {jsonLines "  " (decls.toList.map q)},\n" ++
    s!"  \"graphs\": {jsonLines "  " graphs.toList}\n" ++
    "}\n"

/-- The phases run before the export, as in `strata verify`: type checking, and call
    elimination, which replaces each call by the contract of its callee. -/
def phasesBefore : List Core.PipelinePhase :=
  [Strata.Core.passTypeCheck Core.VerifyOptions.quiet, Strata.Core.passEraseAscriptions,
   Strata.Core.passCallElim]

/-- The phases run after `cfgInvariantsToAsserts`: the checks of the preconditions of built-in
    operations such as `int.safeDiv` (`precondElim`). -/
def phasesAfter : List Core.PipelinePhase := [Strata.Core.passPrecondElim]

/-- `p` with the loop invariants of each `cfg` body, `@[loopInvariant = (e)]` on a block, as
    asserts at the start of the block, labelled `cfgInvariantPrefix ++ "<block>_<i>"`. The loop
    stays: the invariant is checked whenever the block is entered. `precondElim` refuses a block
    with a loop invariant, and then checks the asserts like any other. -/
def cfgInvariantsToAsserts (p : Program) : Except Failure Program := do
  let decls ← p.decls.mapM fun d => match d with
    | .proc proc md =>
      match proc.body with
      | .cfg cfg o => do
        let blocks ← cfg.blocks.mapM fun (l, b) => do
          let invs ← match CFGLoopElim.loopInvariants proc.header.name.name l b with
            | .ok invs => pure invs
            | .error msg => throw (.inputError msg)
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

/-- The `cfg-smt` document of the Core program `pgm`, read from `source` with input context
    `ictx`. -/
def exportProgram (pgm : StrataDDM.Program) (ictx : Lean.Parser.InputContext)
    (source : String) : IO (Except Failure String) := do
  let program ← match Strata.strataProgramToCore pgm ictx with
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
  let program ← match ← (Core.runTransforms program phasesAfter state).toBaseIO with
    | .ok (p, _) => pure p
    | .error e => return .error (errorOf e)
  match programGraphs program with
  | .error e => return .error e
  | .ok gs => render ictx.fileMap source gs

end -- public section

end CoreToCfg
