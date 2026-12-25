# The `cfg-smt` Format: Control-Flow Graphs with SMT-LIB Formulas

`cfg-smt` is a JSON format that hands a Strata Core program to a model checker. A file holds control-flow graphs. Their
edges carry SMT-LIB formulas and terms. The verification task is always the same: show that no error location is
reachable.

The file is a graph, not a program in another language. There are no statements, scopes, contracts or calls, and no
types to infer. A reader needs a JSON parser and an SMT-LIB term parser. It needs no knowledge of Strata.

This document describes version 1. Strata writes it with the `coreToCfg` command (see
[Writing the format with Strata](#writing-the-format-with-strata)). The examples in
[`StrataTest/Backends/CFG/handwritten`](../StrataTest/Backends/CFG/handwritten) are written by hand.

## Who supports what

This is a design decision, and it holds for every change of the writer, the format and the readers.

- **The writer exports everything Strata supports.** Whatever `strata verify` accepts, `coreToCfg` exports, with the
  same meaning. It never refuses or leaves out a construct because a model checker might not handle it. It fails only
  where Strata itself fails: on a program that does not parse or type-check, or that one of Strata's checks rejects
  (exit code 1). Where `strata verify` fails a single check because an expression has no SMT-LIB encoding, the writer
  over-approximates the edges that need it and marks them with `abstraction`, so that the other checks are still
  decided; see [Expressions without an SMT encoding](#expressions-without-an-smt-encoding).
- **A reader rejects what it does not support.** A model checker that meets a sort, a function symbol, a declaration,
  an axiom or a location kind that it cannot handle answers that the input is not supported, and names what it met. It
  does not crash, and it never ignores what it does not understand, since that could change a verdict.

So whether a program can be checked depends only on the reader. Support for a new construct is added in the reader;
the writer and the format stay as they are, unless the format cannot express the construct.

Strata's writer upholds this; [Writing the format with Strata](#writing-the-format-with-strata) lists where it is less
precise than `strata verify`.

## Example

The procedure

```
procedure CountUp(n : int, out y : int)
spec {
  requires int.ge(n, 0);
  ensures [reached]: (y == n);
}
{
  y := 0;
  while (int.lt(y, n))
  {
    y := int.add(y, 1);
  }
};
```

can be written as

```json
{
  "format": "cfg-smt",
  "version": 1,
  "source": "CountUp.core.st",
  "declarations": [],
  "graphs": [
    {
      "name": "CountUp",
      "variables": [
        {"name": "n", "sort": "Int"},
        {"name": "y", "sort": "Int"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "init"},
        {"id": "loop", "loopHead": true},
        {"id": "body"},
        {"id": "exit"},
        {"id": "error", "error": {"label": "reached", "kind": "ensures"}}
      ],
      "edges": [
        {"from": "start", "to": "init", "assume": "(>= n 0)"},
        {"from": "init", "to": "loop", "assign": {"variable": "y", "term": "0"}},
        {"from": "loop", "to": "body", "assume": "(< y n)"},
        {"from": "body", "to": "loop", "assign": {"variable": "y", "term": "(+ y 1)"}},
        {"from": "loop", "to": "exit", "assume": "(not (< y n))"},
        {"from": "exit", "to": "error", "assume": "(not (= y n))"}
      ]
    }
  ]
}
```

## Structure

Fields are required unless marked optional. A reader must reject a `format` or `version` it does not know, and a field
it does not know, since the field may change the meaning of the file ([Who supports what](#who-supports-what)). A new
field comes with a new version, so a reader of version 1 meets none in a file of version 1.

### File

| Field | Type | Meaning |
|---|---|---|
| `format` | string | Always `"cfg-smt"`. A writer puts this field first, so that a tool can recognize the file by its start. |
| `version` | integer | `1` or `2`. Version 2 adds cover locations. A writer writes the lowest version that can express the file, so a file without cover locations is of version 1. |
| `source` | string | The file the graphs come from. Source ranges refer to it. |
| `declarations` | list of strings | SMT-LIB commands that declare the sorts and functions the graphs use, in an order in which they can be replayed. Only `declare-sort`, `define-sort`, `declare-datatype(s)`, `declare-const`, `declare-fun`, `define-fun`, `define-fun-rec` and `define-funs-rec` occur. |
| `graphs` | list of graphs | Each graph is a separate verification task. Names are unique in the file. |

### Graph

| Field | Type | Meaning |
|---|---|---|
| `name` | string | Usually the name of a procedure. |
| `variables` | list of `{"name", "sort"}` | The state of the graph. `name` is an SMT-LIB symbol, `sort` an SMT-LIB sort. Names are unique in the graph and differ from the declared functions. |
| `axioms` | list of strings | Closed formulas that may be assumed in this graph, and only in this graph. |
| `initial` | string | The id of the location where runs start. |
| `locations` | list of locations | |
| `edges` | list of edges | |

### Location

| Field | Type | Meaning |
|---|---|---|
| `id` | string | Unique in the graph. |
| `loopHead` | boolean, optional | `true` if a loop of the source program starts here. A hint: cycles may also exist without it. |
| `error` | object, optional | Present if the location is an error location. An error location has no outgoing edges. |
| `cover` | object, optional, version 2 | Present if the location is a cover location, which should be reachable. It has no outgoing edges, and no `error`. Its object has `label` and an optional `range`, as an `error` object. |

An `error` object describes the property that is violated when the location is reached:

| Field | Type | Meaning |
|---|---|---|
| `label` | string | The label of the property in the source program, or a generated one. For messages only; it need not be unique. |
| `kind` | string | `assert`, `requires`, `ensures`, `invariant`, `measure` or `lemma`. For messages only. |
| `range` | range, optional | Where the property is in the source. |

### Edge

| Field | Type | Meaning |
|---|---|---|
| `from`, `to` | string | Location ids. There may be several edges between the same two locations. |
| `assume` | string | A formula. |
| `assign` | `{"variable", "term"}` | A variable of the graph and a term of its sort. |
| `havoc` | list of strings | Variables of the graph. |
| `range` | range, optional | Where the edge comes from in the source. |
| `abstraction` | string, optional | Present if the edge allows more than the program does. The text says why. See [Abstraction](#abstraction). |

Every edge has exactly one of `assume`, `assign` and `havoc`.

### Range

`{"startLine", "startColumn", "endLine", "endColumn"}`. Lines and columns count from 1. The end column is exclusive.

### Formulas and terms

- They are SMT-LIB 2.7 text. Their free symbols are the graph's variables, the functions in `declarations`, and the
  symbols of the SMT-LIB theories. The logic is `ALL`.
- They are well-sorted without implicit conversions: where a `Real` is expected, the text has `1.0` or `(to_real i)`, not `1`.
- The name of a variable is spelled the same way everywhere in a graph, including the bars of a quoted symbol such as
  `|old g|`.
- The tester of a datatype constructor `C` is written `((_ is C) t)`, as in SMT-LIB 2.6, not as z3's and cvc5's
  `(is-C t)`. z3 reports `(_ is C)` as ambiguous when `C` belongs to a parametric datatype that the file uses at two
  sorts; a reader that passes the text to z3 can write the tester as `is-C` (or `|is-C|` for a quoted `C`), as
  `check_cfg.py` does.

#### Symbols new in SMT-LIB 2.7

A reader whose term parser only knows SMT-LIB 2.6 must translate these. Files that `coreToCfg` writes use these and no
other symbols that are new in 2.7. In the table, `x` and `y` have sort `(_ BitVec n)` and `i` has sort `Int`.

| Symbol | Meaning | Written with SMT-LIB 2.6 |
|---|---|---|
| `(bvsaddo x y)` | the signed sum overflows | `(not (= ((_ sign_extend 1) (bvadd x y)) (bvadd ((_ sign_extend 1) x) ((_ sign_extend 1) y))))` |
| `(bvssubo x y)` | the signed difference overflows | as `bvsaddo`, with `bvsub` |
| `(bvsmulo x y)` | the signed product overflows | as `bvsaddo`, with `bvmul` and `(_ sign_extend n)` |
| `(ubv_to_int x)` | `x` read as an unsigned number | no 2.6 symbol; z3 and cvc5 also accept `(bv2nat x)` |
| `(sbv_to_int x)` | `x` read as a signed number | `(ite (bvslt x (_ bv0 n)) (- (ubv_to_int x) 2^n) (ubv_to_int x))`, with `2^n` as a numeral |
| `((_ int_to_bv n) i)` | `i` modulo 2^n | no 2.6 symbol; z3 and cvc5 also accept `((_ int2bv n) i)` |

Strata's other overflow checks (negation, signed division, the unsigned ones) are written with SMT-LIB 2.6 operators.

## Meaning

A **state** assigns a value to each variable. A **run** starts in the `initial` location with arbitrary values and
follows edges:

- `assume` can be taken only in a state that satisfies the formula, and does not change the state.
- `assign` evaluates the term in the current state and stores it in the variable.
- `havoc` gives each listed variable an arbitrary value.

If several edges can be taken, any of them may be. If none can, the run ends there, which is not an error.

A graph is **correct** if, for every interpretation of the declared symbols that satisfies its `axioms`, no run reaches an
error location. Nothing is claimed about termination.

A cover location is **covered** if, for some interpretation of the declared symbols that satisfies the `axioms`, some
run reaches it. Each cover location has its own verdict; whether it is covered does not affect whether the graph is
correct.

Division by zero and similar cases follow SMT-LIB: `(div x 0)` has an unspecified value, and it is the same value whenever
`x` is the same.

### Abstraction

An edge with `abstraction` stands for something the graph describes only approximately, such as a call that is replaced by
the contract of the callee. The graph then has more runs than the program:

- If no error location is reachable, the program is correct.
- If an error location is reachable without such an edge, the program violates the property.
- If it is reachable only through such an edge, the violation may not exist in the program. A tool should report that it
  could not prove the property.

For a cover location it is the other way round: if it is not reachable, it is not covered in the program either; if it is
reachable only through such an edge, the program may not cover it, and a tool should report that it could not decide.

## How Strata Core maps to the format

| Strata Core | In the graph |
|---|---|
| Procedure with a body | One graph. `requires` is assumed at the start, `ensures` is checked at the end. |
| Procedure without a body | No graph. |
| `old g` of an `inout` parameter | A variable that is assigned the value of `g` at the start. |
| `assert e` | An edge with `(not e)` to an error location, and an edge with `true` onward. Later checks do not assume `e`. |
| `cover e` | An edge with `e` to a cover location, and an edge with `true` onward. |
| `cover e` that no run reaches, such as one after an `exit` | A cover location with no edge into it, so it is not covered, as `strata verify` fails such a cover. An `assert` there is left out, as it holds. |
| A check over a function type (lambda lifting marks it) | A solver's model may hold only some of the functions of a function type, so `strata verify` reports a counterexample of such a check as unknown. The edge of Strata's marker before the check, or for a lemma an edge `true` before its check, has `abstraction`. A lemma's outermost `forall` binders do not mark it: as in `strata verify`, they stand for free variables, which a model gives real functions. |
| A recursive function with a body and no per-constructor axioms | It is declared without a definition, as in `strata verify`'s SMT queries. A call whose arguments are values is unfolded on an edge, as `strata verify`'s evaluator unfolds it; axioms are not unfolded, as in `strata verify`. An edge that still applies such a function, or a function whose body or an axiom depends on one, has `abstraction`. |
| A check whose query holds a string value outside every range constraint (string rewrite) | `strata verify` writes strings of other types as SMT-LIB strings and keeps a value within its encoding only where a binder introduces it. A function with no body whose result has such a type gets the axiom `∀ x̄. C(f(x̄))` that its results are encodings, which `strata verify` does not state (its checks are unknown there); this is the one place where the export is more precise than `strata verify`. A term with no exact translation (`StringsToSmt.Abs.<k>`, `StringsToSmt.CastU8Off`) and other values the rewrite leaves unconstrained get no axiom: the edge into a check that reads one has `abstraction`. The checks of a structured loop's invariants and measure are built after the rewrite; they are marked when the rewrite would flag the loop. |
| Loop | A cycle. The loop is not cut. Its invariants are checked at the loop head like asserts. |
| `decreases m` | Checks that `m` is not negative when an iteration starts and is smaller when it ends. Both checks are in the loop body, after the loop condition, so `m` may be negative where the loop is not entered or ends. |
| Call | The contract of the callee: `requires` is checked (kind `requires`) and then assumed, `free requires` is assumed, outputs are set to arbitrary values, and `ensures` is assumed. If the callee has a body, the edge that assumes its `ensures` has `abstraction`, as the body may do less than the contract allows. A callee without a body means its contract, so the edges are exact. |
| `cfg` body | Its blocks, under their own labels. The invariants of a block, `@[loopInvariant = (e)]`, are checked each time the block is entered. An invariant that is not an expression is an error, unless its block cannot be reached from the entry: then it is left out, as `strata verify --vcgen symexec` never enters that block. |
| Lemma | One graph with one edge to an error location. Strata adds lemmas of its own, such as the termination of a recursive function. |
| Function | `define-fun` in `declarations`, or `declare-fun` without a body. A recursive function is declared, and its equations, one for each constructor of its `@[cases]` parameter, are `axioms` that hold only under a guard; see [Equations of recursive functions](#equations-of-recursive-functions). |
| Type declaration, datatype | `declare-sort`, `declare-datatype(s)`. |
| `axiom`, `distinct` | `axioms` of the graphs of the procedures and lemmas declared after it, with the guards of the recursive functions it depends on. |
| Type parameter of a procedure or lemma | A declared sort. A polymorphic function is copied for each type it is used at. |
| `Map K V` | `(Array K V)`. Two maps with equal entries are equal. |
| `string`, `regex`, `Seq T`, `Set T` | The sorts `strata verify` uses: `String`, `RegLan`, `(Seq T)` and `(Array T Bool)`. |

Declarations, the equations of functions and axioms are encoded as `strata verify` encodes them, by the same code.

### Equations of recursive functions

The equations of a recursive function are consistent only if it terminates, which its termination lemmas check. Those of
`g(n) = g(n) + 1` contradict each other, and would prove every check of the file. `strata verify` gives a check only the
definitions of the functions that the check and the assumptions before it depend on, and states a termination lemma
without the functions of the recursive block. The writer follows the same rule within one file:

- For each recursive function `g` with equations, `declarations` has a Boolean constant, its **guard**, usually
  `|$__def#g|`. Each equation is an axiom `(=> |$__def#g| equation)`.
- An `assume` edge, such as the edge of a check, assumes the guard of each function that its formula depends on: that the
  formula applies, that the definition of such a function applies, or that the value of a variable the formula reads was
  computed with. The formula `e` becomes `(and guard e)`, and the edge of a check `(not (=> guard e))`.
- An `assign` assumes no guard. The guard is a constant, so assumed where the variable is read it also gives the equations
  for the value assigned before.
- The guards of the functions an `axiom` or `distinct` declaration depends on are `axioms` of the graphs it holds in.

A reader needs to know nothing about guards. If no edge on a run assumes the guard of `g`, the guard can be false, and the
equations of `g` say nothing about that run. A check that does depend on `g` is only worth as much as the termination
lemmas of `g`, as in `strata verify`: a program is correct only if all its graphs are.

A graph can still assume more than `strata verify`, never less: where branches or iterations of a loop meet, a variable
depends on the functions of every assignment that may reach that point, whichever run is taken.

A model checker can prove a loop without a sufficient invariant, as the loop is still there. `strata verify` cuts loops and
needs the invariant.

## Writing the format with Strata

```
strataLaurel coreToCfg Program.core.st [--output Program.cfg.json] [--heap-api on|off]
```

writes one graph for each procedure with a body and each lemma. The `strataLaurel` executable is built by
`lake build strataLaurel`. The output file is named after the input by default. `source` is the input path as given on
the command line. `--heap-api on` admits the heap API, as for `strata verify --heap-api on`: it is elaborated to ordinary
Core, whose types, functions and axioms are exported like any other.

The exporter checks the same properties as `strata verify`, including the checks it adds for built-in operations with
preconditions, such as the divisor of `int.safeDiv`. Names it generates start with `$__`: locations named after blocks
of the lowered program, the labels of unlabelled invariants and of measure checks, and variables for loop measures,
nondeterministic branches, and the arguments of calls. Location names carry no meaning. The label of a `requires`
checked at a call is the label of the `requires`, perhaps with a number appended; the label of an invariant of a `cfg`
body is the block's label and the invariant's number.

The exit code is 0 on success, 1 for a program that does not parse or type-check or that one of Strata's checks rejects
(such as a recursive function without a termination measure), 3 for an internal error, and 4 for a construct that
cannot be exported. The message names the construct. Nothing is left out silently.

By the rule in [Who supports what](#who-supports-what), exit codes 1 and 4 are only for programs that `strata verify`
fails on as a whole as well. One construct is exported less precisely than `strata verify --vcgen symexec` checks it: a
lambda inside a `cfg` body. The phase that lifts lambdas does not take `cfg` bodies, so such a lambda has no SMT encoding
and the edges that need it are over-approximated (see below), while symbolic execution reduces it.

### Expressions without an SMT encoding

Some expressions that Strata accepts have no SMT-LIB encoding, such as a regular expression `re.loop` whose bound is not
a literal, a value of a function type whose sort would be an array indexed by an array, or a string type of another
dialect. `strata verify` fails only the checks that need one. The writer does the same by over-approximating, each time
with an `abstraction` that gives Strata's reason:

| What has no encoding | In the graph |
|---|---|
| The formula of an edge, or a function or datatype it uses | `assume` becomes `true`, `assign` becomes `havoc`. A check whose formula has no encoding is therefore reachable through that edge, and its verdict is "could not prove". |
| A variable, such as one whose sort has none or that has two types | It is not a variable of the graph. Every edge that reads it is over-approximated as above; an `assign` or `havoc` of it is `true`. |
| An `axiom` or `distinct` declaration | It is not among the `axioms` of a graph. Each graph it holds in starts with an extra location and an edge `true` with `abstraction` to the old initial location, so that a violation found in that graph is reported as "could not prove". |

Since the graph only gets more runs, a verdict "correct" stays sound, and a reachable error location is reported as a
violation only if no such edge is on the way.

## Checking a file

[`StrataTest/Backends/CFG/check_cfg.py`](../StrataTest/Backends/CFG/check_cfg.py) checks that a file is well-formed and
searches for runs of bounded length that reach an error location. It needs Python and `z3`. It is also an example of a
reader.

```
python3 StrataTest/Backends/CFG/check_cfg.py --bound 20 file.cfg.json
```

Its tests are in `test_check_cfg.py` in the same directory.
