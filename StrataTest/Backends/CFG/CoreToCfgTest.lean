/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

meta import Strata.Cli.CoreCommands
meta import Strata.Backends.CFG.CoreToCfg

/-! # `coreToCfg`: Strata Core as `cfg-smt` graphs

The exact output for two example programs, and one test for each construct that the export
rejects. `test_check_cfg.py` checks that exported graphs have the verdicts of the hand-written
graphs in `handwritten/`. -/

meta section

/-- Export the Core program `text`, read as file `name`, and print the document or the failure. -/
private def run (name text : String) (heapApi : Bool := false) (summary : Bool := false)
    (approximations : Bool := false) : IO Unit := do
  let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
  let ictx := Lean.Parser.mkInputContext text name
  match ← StrataDDM.readStrataText fm name text.toUTF8 with
  | .dialect _ => throw (IO.userError "not a program")
  | .program pgm =>
    match ← CoreToCfg.exportProgram pgm ictx name heapApi with
    | .ok json =>
      if !summary then IO.print json else
      -- The names of the graphs and the number of declarations and axioms.
      match Lean.Json.parse json with
      | .error e => IO.println s!"not JSON: {e}"
      | .ok j =>
        let decls := ((j.getObjValD "declarations").getArr?.toOption.getD #[]).size
        IO.println s!"declarations: {decls}"
        for g in (j.getObjValD "graphs").getArr?.toOption.getD #[] do
          let name := (g.getObjValD "name").getStr?.toOption.getD "?"
          let axioms := ((g.getObjValD "axioms").getArr?.toOption.getD #[]).size
          let vars := ((g.getObjValD "variables").getArr?.toOption.getD #[]).toList.map fun v =>
            s!"{(v.getObjValD "name").getStr?.toOption.getD "?"} : \
               {(v.getObjValD "sort").getStr?.toOption.getD "?"}"
          IO.println s!"graph {name}: {axioms} axioms, variables {vars}"
          if approximations then
            for e in (g.getObjValD "edges").getArr?.toOption.getD #[] do
              if let .ok a := (e.getObjValD "abstraction").getStr? then
                let str (k : String) := (e.getObjValD k).getStr?.toOption.getD "?"
                IO.println s!"  {str "from"} -> {str "to"}: {a}"
    | .error (.inputError m) => IO.println s!"input error: {m}"
    | .error (.knownLimitation m) => IO.println s!"known limitation: {m}"
    | .error (.internalError m) => IO.println s!"internal error: {m}"

/-! ## Examples -/

-- `Examples/SimpleProc.core.st` without its license header. Two `ensures`, no `old`: the inout
-- parameter `g` is not read, so it gets no snapshot.
/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "SimpleProc.core.st",
  "declarations": [],
  "graphs": [
    {
      "name": "Test",
      "variables": [
        {"name": "g", "sort": "Bool"},
        {"name": "x", "sort": "Bool"},
        {"name": "y", "sort": "Bool"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "$__s2u_l$_1"},
        {"id": "exit"},
        {"id": "error#0", "error": {"label": "Test_ensures_0", "kind": "ensures", "range": {"startLine": 4, "startColumn": 3, "endLine": 4, "endColumn": 20}}},
        {"id": "error#1", "error": {"label": "Test_ensures_1", "kind": "ensures", "range": {"startLine": 5, "startColumn": 3, "endLine": 5, "endColumn": 20}}}
      ],
      "edges": [
        {"from": "start", "to": "$__s2u_l$_1", "assume": "true"},
        {"from": "$__s2u_l$_1", "to": "exit", "assign": {"variable": "y", "term": "(or x x)"}, "range": {"startLine": 8, "startColumn": 3, "endLine": 8, "endColumn": 15}},
        {"from": "exit", "to": "error#0", "assume": "(not (= y x))", "range": {"startLine": 4, "startColumn": 3, "endLine": 4, "endColumn": 20}},
        {"from": "exit", "to": "error#1", "assume": "(not (= x y))", "range": {"startLine": 5, "startColumn": 3, "endLine": 5, "endColumn": 20}}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "SimpleProc.core.st" "program Core;
procedure Test(inout g : bool, x : bool, out y : bool)
spec {
  ensures (y == x);
  ensures (x == y);
}
{
  y := x || x;
};
"

-- `Examples/LoopSimple.core.st` without its license header: a loop with a measure and two
-- unlabelled invariants, and asserts after the loop.
/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "LoopSimple.core.st",
  "declarations": [],
  "graphs": [
    {
      "name": "loopSimple",
      "variables": [
        {"name": "n", "sort": "Int"},
        {"name": "r", "sort": "Int"},
        {"name": "sum", "sort": "Int"},
        {"name": "i", "sort": "Int"},
        {"name": "$__loop_measure_loop_0", "sort": "Int"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "$__s2u_before_loop$_6"},
        {"id": "$__s2u_before_loop$_6#1"},
        {"id": "$__s2u_before_loop$_6#2"},
        {"id": "$__s2u_before_loop$_6#3"},
        {"id": "$__s2u_loop_entry$_2", "loopHead": true},
        {"id": "$__s2u_loop_entry$_2#1"},
        {"id": "$__s2u_loop_entry$_2#2"},
        {"id": "$__s2u_l$_3"},
        {"id": "$__s2u_l$_3#1"},
        {"id": "$__s2u_l$_3#2"},
        {"id": "$__s2u_l$_3#3"},
        {"id": "$__s2u_l$_3#4"},
        {"id": "$__s2u_l$_1"},
        {"id": "$__s2u_l$_1#1"},
        {"id": "$__s2u_l$_1#2"},
        {"id": "exit"},
        {"id": "error#0", "error": {"label": "$__s2u_inv$_4", "kind": "invariant", "range": {"startLine": 15, "startColumn": 15, "endLine": 15, "endColumn": 27}}},
        {"id": "error#1", "error": {"label": "$__s2u_inv$_5", "kind": "invariant", "range": {"startLine": 16, "startColumn": 16, "endLine": 16, "endColumn": 60}}},
        {"id": "error#2", "error": {"label": "insertLoopInvAssert_measure_lb_loop_0", "kind": "measure", "range": {"startLine": 14, "startColumn": 15, "endLine": 14, "endColumn": 28}}},
        {"id": "error#3", "error": {"label": "insertLoopInvAssert_measure_decrease_loop_0", "kind": "measure", "range": {"startLine": 14, "startColumn": 15, "endLine": 14, "endColumn": 28}}},
        {"id": "error#4", "error": {"label": "sum_assert", "kind": "assert", "range": {"startLine": 21, "startColumn": 3, "endLine": 21, "endColumn": 71}}},
        {"id": "error#5", "error": {"label": "neg_cond", "kind": "assert", "range": {"startLine": 22, "startColumn": 3, "endLine": 22, "endColumn": 31}}}
      ],
      "edges": [
        {"from": "start", "to": "$__s2u_before_loop$_6", "assume": "(>= n 0)", "range": {"startLine": 5, "startColumn": 3, "endLine": 5, "endColumn": 27}},
        {"from": "$__s2u_before_loop$_6", "to": "$__s2u_before_loop$_6#1", "havoc": ["sum"], "range": {"startLine": 8, "startColumn": 3, "endLine": 8, "endColumn": 17}},
        {"from": "$__s2u_before_loop$_6#1", "to": "$__s2u_before_loop$_6#2", "havoc": ["i"], "range": {"startLine": 9, "startColumn": 3, "endLine": 9, "endColumn": 15}},
        {"from": "$__s2u_before_loop$_6#2", "to": "$__s2u_before_loop$_6#3", "assign": {"variable": "sum", "term": "0"}, "range": {"startLine": 11, "startColumn": 3, "endLine": 11, "endColumn": 12}},
        {"from": "$__s2u_before_loop$_6#3", "to": "$__s2u_loop_entry$_2", "assign": {"variable": "i", "term": "0"}, "range": {"startLine": 12, "startColumn": 3, "endLine": 12, "endColumn": 10}},
        {"from": "$__s2u_loop_entry$_2", "to": "error#0", "assume": "(not (<= i n))", "range": {"startLine": 15, "startColumn": 15, "endLine": 15, "endColumn": 27}},
        {"from": "$__s2u_loop_entry$_2", "to": "$__s2u_loop_entry$_2#1", "assume": "true"},
        {"from": "$__s2u_loop_entry$_2#1", "to": "error#1", "assume": "(not (= (div (* i (- i 1)) 2) sum))", "range": {"startLine": 16, "startColumn": 16, "endLine": 16, "endColumn": 60}},
        {"from": "$__s2u_loop_entry$_2#1", "to": "$__s2u_loop_entry$_2#2", "assume": "true"},
        {"from": "$__s2u_loop_entry$_2#2", "to": "$__s2u_l$_3", "assume": "(< i n)", "range": {"startLine": 13, "startColumn": 9, "endLine": 13, "endColumn": 21}},
        {"from": "$__s2u_loop_entry$_2#2", "to": "$__s2u_l$_1", "assume": "(not (< i n))", "range": {"startLine": 13, "startColumn": 9, "endLine": 13, "endColumn": 21}},
        {"from": "$__s2u_l$_3", "to": "$__s2u_l$_3#1", "assign": {"variable": "$__loop_measure_loop_0", "term": "(- n i)"}, "range": {"startLine": 14, "startColumn": 15, "endLine": 14, "endColumn": 28}},
        {"from": "$__s2u_l$_3#1", "to": "error#2", "assume": "(not (not (< $__loop_measure_loop_0 0)))", "range": {"startLine": 14, "startColumn": 15, "endLine": 14, "endColumn": 28}},
        {"from": "$__s2u_l$_3#1", "to": "$__s2u_l$_3#2", "assume": "true"},
        {"from": "$__s2u_l$_3#2", "to": "$__s2u_l$_3#3", "assign": {"variable": "sum", "term": "(+ sum i)"}, "range": {"startLine": 18, "startColumn": 5, "endLine": 18, "endColumn": 28}},
        {"from": "$__s2u_l$_3#3", "to": "$__s2u_l$_3#4", "assign": {"variable": "i", "term": "(+ i 1)"}, "range": {"startLine": 19, "startColumn": 5, "endLine": 19, "endColumn": 24}},
        {"from": "$__s2u_l$_3#4", "to": "error#3", "assume": "(not (< (- n i) $__loop_measure_loop_0))", "range": {"startLine": 14, "startColumn": 15, "endLine": 14, "endColumn": 28}},
        {"from": "$__s2u_l$_3#4", "to": "$__s2u_loop_entry$_2", "assume": "true"},
        {"from": "$__s2u_l$_1", "to": "error#4", "assume": "(not (= (div (* n (- n 1)) 2) sum))", "range": {"startLine": 21, "startColumn": 3, "endLine": 21, "endColumn": 71}},
        {"from": "$__s2u_l$_1", "to": "$__s2u_l$_1#1", "assume": "true"},
        {"from": "$__s2u_l$_1#1", "to": "error#5", "assume": "(not (= i n))", "range": {"startLine": 22, "startColumn": 3, "endLine": 22, "endColumn": 31}},
        {"from": "$__s2u_l$_1#1", "to": "$__s2u_l$_1#2", "assume": "true"},
        {"from": "$__s2u_l$_1#2", "to": "exit", "assign": {"variable": "r", "term": "sum"}, "range": {"startLine": 23, "startColumn": 3, "endLine": 23, "endColumn": 12}}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "LoopSimple.core.st" "program Core;

procedure loopSimple (n: int, out r: int)
spec {
  requires (int.ge(n, 0));
}
{
  var sum : int;
  var i : int;

  sum := 0;
  i := 0;
  while(int.lt(i, n))
    decreases int.sub(n, i)
    invariant int.le(i, n)
    invariant (int.div(int.mul(i, int.sub(i, 1)), 2) == sum)
  {
    sum := int.add(sum, i);
    i := int.add(i, 1);
  }
  assert [sum_assert]: (int.div(int.mul(n, int.sub(n, 1)), 2) == sum);
  assert [neg_cond]: (i == n);
  r := sum;
};
"

-- `old`, a nondeterministic branch, `assume`, a labelled block with `exit`, a free `ensures`
-- (not checked) and a checked division, whose divisor `precondElim` checks.
/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "Features.core.st",
  "declarations": [],
  "graphs": [
    {
      "name": "P",
      "variables": [
        {"name": "g", "sort": "Int"},
        {"name": "d", "sort": "Int"},
        {"name": "|old g|", "sort": "Int"},
        {"name": "$__s2u_nondet_ite$_7", "sort": "Bool"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "start#1"},
        {"id": "$__s2u_ite$_8"},
        {"id": "$__s2u_ite$_8#1"},
        {"id": "$__s2u_l$_5"},
        {"id": "$__s2u_l$_6"},
        {"id": "$__s2u_ite$_3"},
        {"id": "$__s2u_l$_1"},
        {"id": "$__s2u_l$_1#1"},
        {"id": "exit"},
        {"id": "error#0", "error": {"label": "set_g_calls_Int.SafeDiv_0", "kind": "assert", "range": {"startLine": 12, "startColumn": 5, "endLine": 12, "endColumn": 41}}},
        {"id": "error#1", "error": {"label": "grows", "kind": "ensures", "range": {"startLine": 6, "startColumn": 3, "endLine": 6, "endColumn": 37}}}
      ],
      "edges": [
        {"from": "start", "to": "start#1", "assign": {"variable": "|old g|", "term": "g"}},
        {"from": "start#1", "to": "$__s2u_ite$_8", "assume": "(> d 0)", "range": {"startLine": 4, "startColumn": 3, "endLine": 4, "endColumn": 32}},
        {"from": "$__s2u_ite$_8", "to": "$__s2u_ite$_8#1", "havoc": ["$__s2u_nondet_ite$_7"]},
        {"from": "$__s2u_ite$_8#1", "to": "$__s2u_l$_5", "assume": "$__s2u_nondet_ite$_7"},
        {"from": "$__s2u_ite$_8#1", "to": "$__s2u_l$_6", "assume": "(not $__s2u_nondet_ite$_7)"},
        {"from": "$__s2u_l$_5", "to": "$__s2u_ite$_3", "assign": {"variable": "g", "term": "(+ g 1)"}, "range": {"startLine": 9, "startColumn": 10, "endLine": 9, "endColumn": 29}},
        {"from": "$__s2u_l$_6", "to": "$__s2u_ite$_3", "assume": "(>= g 0)", "range": {"startLine": 9, "startColumn": 39, "endLine": 9, "endColumn": 59}},
        {"from": "$__s2u_ite$_3", "to": "exit", "assume": "(> g 10)", "range": {"startLine": 11, "startColumn": 9, "endLine": 11, "endColumn": 22}},
        {"from": "$__s2u_ite$_3", "to": "$__s2u_l$_1", "assume": "(not (> g 10))", "range": {"startLine": 11, "startColumn": 9, "endLine": 11, "endColumn": 22}},
        {"from": "$__s2u_l$_1", "to": "error#0", "assume": "(not (not (= d 0)))", "range": {"startLine": 12, "startColumn": 5, "endLine": 12, "endColumn": 41}},
        {"from": "$__s2u_l$_1", "to": "$__s2u_l$_1#1", "assume": "true"},
        {"from": "$__s2u_l$_1#1", "to": "exit", "assign": {"variable": "g", "term": "(+ g (div 10 d))"}, "range": {"startLine": 12, "startColumn": 5, "endLine": 12, "endColumn": 41}},
        {"from": "exit", "to": "error#1", "assume": "(not (>= g |old g|))", "range": {"startLine": 6, "startColumn": 3, "endLine": 6, "endColumn": 37}}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "Features.core.st" "program Core;
procedure P(inout g : int, d : int)
spec {
  requires [pos]: int.gt(d, 0);
  free ensures [free_post]: (g == 0);
  ensures [grows]: int.ge(g, old g);
}
{
  if * { g := int.add(g, 1); } else { assume int.ge(g, 0); }
  outer: {
    if (int.gt(g, 10)) { exit outer; }
    g := int.add(g, int.safeDiv(10, d));
  }
};
"

-- A lemma is one edge to an error location.
/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "Lemma.core.st",
  "declarations": [],
  "graphs": [
    {
      "name": "plus_zero",
      "variables": [],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "error#0", "error": {"label": "plus_zero", "kind": "lemma", "range": {"startLine": 2, "startColumn": 1, "endLine": 2, "endColumn": 49}}}
      ],
      "edges": [
        {"from": "start", "to": "error#0", "assume": "(not (forall ((x Int)) (= (+ x 0) x)))", "range": {"startLine": 2, "startColumn": 1, "endLine": 2, "endColumn": 49}}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "Lemma.core.st" "program Core;
lemma [plus_zero] (x : int): int.add(x, 0) == x;
"

/-! ## Calls and `cfg` bodies -/

-- `Examples/DoubleTwice.core.st` without its license header. `Double` has a body, so its contract
-- at the calls is an abstraction.
/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "DoubleTwice.core.st",
  "declarations": [],
  "graphs": [
    {
      "name": "Double",
      "variables": [
        {"name": "n", "sort": "Int"},
        {"name": "result", "sort": "Int"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "$__s2u_l$_1"},
        {"id": "exit"},
        {"id": "error#0", "error": {"label": "double_correct", "kind": "ensures", "range": {"startLine": 5, "startColumn": 3, "endLine": 5, "endColumn": 55}}}
      ],
      "edges": [
        {"from": "start", "to": "$__s2u_l$_1", "assume": "true"},
        {"from": "$__s2u_l$_1", "to": "exit", "assign": {"variable": "result", "term": "(+ n n)"}, "range": {"startLine": 8, "startColumn": 3, "endLine": 8, "endColumn": 27}},
        {"from": "exit", "to": "error#0", "assume": "(not (= result (* n 2)))", "range": {"startLine": 5, "startColumn": 3, "endLine": 5, "endColumn": 55}}
      ]
    },
    {
      "name": "TestProc",
      "variables": [
        {"name": "x", "sort": "Int"},
        {"name": "output", "sort": "Int"},
        {"name": "$__callElimTmp_arg_0", "sort": "Int"},
        {"name": "$__callElimTmp_output_1", "sort": "Int"},
        {"name": "$__callElimTmp_arg_3", "sort": "Int"},
        {"name": "$__callElimTmp_output_4", "sort": "Int"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "$__s2u_l$_1"},
        {"id": "$__s2u_l$_1#1"},
        {"id": "$__s2u_l$_1#2"},
        {"id": "$__s2u_l$_1#3"},
        {"id": "$__s2u_l$_1#4"},
        {"id": "$__s2u_l$_1#5"},
        {"id": "$__s2u_l$_1#6"},
        {"id": "$__s2u_l$_1#7"},
        {"id": "exit"},
        {"id": "error#0", "error": {"label": "testProc_result", "kind": "ensures", "range": {"startLine": 13, "startColumn": 3, "endLine": 13, "endColumn": 56}}}
      ],
      "edges": [
        {"from": "start", "to": "$__s2u_l$_1", "assume": "true"},
        {"from": "$__s2u_l$_1", "to": "$__s2u_l$_1#1", "assign": {"variable": "$__callElimTmp_arg_0", "term": "x"}, "range": {"startLine": 16, "startColumn": 3, "endLine": 16, "endColumn": 30}},
        {"from": "$__s2u_l$_1#1", "to": "$__s2u_l$_1#2", "assign": {"variable": "$__callElimTmp_output_1", "term": "output"}, "range": {"startLine": 16, "startColumn": 3, "endLine": 16, "endColumn": 30}},
        {"from": "$__s2u_l$_1#2", "to": "$__s2u_l$_1#3", "havoc": ["output"], "range": {"startLine": 16, "startColumn": 3, "endLine": 16, "endColumn": 30}},
        {"from": "$__s2u_l$_1#3", "to": "$__s2u_l$_1#4", "assume": "(= output (* $__callElimTmp_arg_0 2))", "range": {"startLine": 16, "startColumn": 3, "endLine": 16, "endColumn": 30}, "abstraction": "a call is replaced by the contract of the callee"},
        {"from": "$__s2u_l$_1#4", "to": "$__s2u_l$_1#5", "assign": {"variable": "$__callElimTmp_arg_3", "term": "output"}, "range": {"startLine": 17, "startColumn": 3, "endLine": 17, "endColumn": 35}},
        {"from": "$__s2u_l$_1#5", "to": "$__s2u_l$_1#6", "assign": {"variable": "$__callElimTmp_output_4", "term": "output"}, "range": {"startLine": 17, "startColumn": 3, "endLine": 17, "endColumn": 35}},
        {"from": "$__s2u_l$_1#6", "to": "$__s2u_l$_1#7", "havoc": ["output"], "range": {"startLine": 17, "startColumn": 3, "endLine": 17, "endColumn": 35}},
        {"from": "$__s2u_l$_1#7", "to": "exit", "assume": "(= output (* $__callElimTmp_arg_3 2))", "range": {"startLine": 17, "startColumn": 3, "endLine": 17, "endColumn": 35}, "abstraction": "a call is replaced by the contract of the callee"},
        {"from": "exit", "to": "error#0", "assume": "(not (= output (* x 4)))", "range": {"startLine": 13, "startColumn": 3, "endLine": 13, "endColumn": 56}}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "DoubleTwice.core.st" "program Core;

procedure Double(n : int, out result : int)
spec {
  ensures [double_correct]: (result == int.mul(n, 2));
}
{
  result := int.add(n, n);
};

procedure TestProc(x : int, out output : int)
spec {
  ensures [testProc_result]: (output == int.mul(x, 4));
}
{
  call Double(x, out output);
  call Double(output, out output);
};
"

-- `Examples/CFGSimple.core.st` without its license header: `cfg` bodies, one with a loop whose
-- invariant is checked at its header.
/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "CFGSimple.core.st",
  "declarations": [],
  "graphs": [
    {
      "name": "Max",
      "variables": [
        {"name": "x", "sort": "Int"},
        {"name": "y", "sort": "Int"},
        {"name": "m", "sort": "Int"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "entry"},
        {"id": "then_branch"},
        {"id": "else_branch"},
        {"id": "exit"},
        {"id": "error#0", "error": {"label": "Max_ensures_0", "kind": "ensures", "range": {"startLine": 5, "startColumn": 3, "endLine": 5, "endColumn": 26}}},
        {"id": "error#1", "error": {"label": "Max_ensures_1", "kind": "ensures", "range": {"startLine": 6, "startColumn": 3, "endLine": 6, "endColumn": 26}}},
        {"id": "error#2", "error": {"label": "Max_ensures_2", "kind": "ensures", "range": {"startLine": 7, "startColumn": 3, "endLine": 7, "endColumn": 30}}}
      ],
      "edges": [
        {"from": "start", "to": "entry", "assume": "true"},
        {"from": "entry", "to": "then_branch", "assume": "(>= x y)", "range": {"startLine": 11, "startColumn": 5, "endLine": 11, "endColumn": 66}},
        {"from": "entry", "to": "else_branch", "assume": "(not (>= x y))", "range": {"startLine": 11, "startColumn": 5, "endLine": 11, "endColumn": 66}},
        {"from": "then_branch", "to": "exit", "assign": {"variable": "m", "term": "x"}, "range": {"startLine": 14, "startColumn": 5, "endLine": 14, "endColumn": 12}},
        {"from": "else_branch", "to": "exit", "assign": {"variable": "m", "term": "y"}, "range": {"startLine": 18, "startColumn": 5, "endLine": 18, "endColumn": 12}},
        {"from": "exit", "to": "error#0", "assume": "(not (>= m x))", "range": {"startLine": 5, "startColumn": 3, "endLine": 5, "endColumn": 26}},
        {"from": "exit", "to": "error#1", "assume": "(not (>= m y))", "range": {"startLine": 6, "startColumn": 3, "endLine": 6, "endColumn": 26}},
        {"from": "exit", "to": "error#2", "assume": "(not (or (= m x) (= m y)))", "range": {"startLine": 7, "startColumn": 3, "endLine": 7, "endColumn": 30}}
      ]
    },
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
        {"id": "entry"},
        {"id": "loop", "loopHead": true},
        {"id": "loop#1"},
        {"id": "body"},
        {"id": "exit"},
        {"id": "error#0", "error": {"label": "loop_0", "kind": "invariant", "range": {"startLine": 36, "startColumn": 22, "endLine": 36, "endColumn": 34}}},
        {"id": "error#1", "error": {"label": "CountUp_ensures_1", "kind": "ensures", "range": {"startLine": 29, "startColumn": 3, "endLine": 29, "endColumn": 20}}}
      ],
      "edges": [
        {"from": "start", "to": "entry", "assume": "(>= n 0)", "range": {"startLine": 28, "startColumn": 3, "endLine": 28, "endColumn": 27}},
        {"from": "entry", "to": "loop", "assign": {"variable": "y", "term": "0"}, "range": {"startLine": 33, "startColumn": 5, "endLine": 33, "endColumn": 12}},
        {"from": "loop", "to": "error#0", "assume": "(not (<= y n))", "range": {"startLine": 36, "startColumn": 22, "endLine": 36, "endColumn": 34}},
        {"from": "loop", "to": "loop#1", "assume": "true"},
        {"from": "loop#1", "to": "body", "assume": "(< y n)", "range": {"startLine": 38, "startColumn": 5, "endLine": 38, "endColumn": 52}},
        {"from": "loop#1", "to": "exit", "assume": "(not (< y n))", "range": {"startLine": 38, "startColumn": 5, "endLine": 38, "endColumn": 52}},
        {"from": "body", "to": "loop", "assign": {"variable": "y", "term": "(+ y 1)"}, "range": {"startLine": 41, "startColumn": 5, "endLine": 41, "endColumn": 24}},
        {"from": "exit", "to": "error#1", "assume": "(not (= y n))", "range": {"startLine": 29, "startColumn": 3, "endLine": 29, "endColumn": 20}}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "CFGSimple.core.st" "program Core;

procedure Max(x : int, y : int, out m : int)
spec {
  ensures (int.ge(m, x));
  ensures (int.ge(m, y));
  ensures (m == x || m == y);
}
cfg entry {
  entry: {
    branch (int.ge(x, y)) goto then_branch else goto else_branch;
  }
  then_branch: {
    m := x;
    goto done;
  }
  else_branch: {
    m := y;
    goto done;
  }
  done: {
    return;
  }
};

procedure CountUp(n : int, out y : int)
spec {
  requires (int.ge(n, 0));
  ensures (y == n);
}
cfg entry {
  entry: {
    y := 0;
    goto loop;
  }
  @[loopInvariant = (int.le(y, n))]
  loop: {
    branch (int.lt(y, n)) goto body else goto done;
  }
  body: {
    y := int.add(y, 1);
    goto loop;
  }
  done: {
    return;
  }
};
"

-- A call checks the callee's `requires`, assumes its `free requires` unchecked, and assumes its
-- `ensures` after setting its outputs to arbitrary values. In the callee's own graph both
-- `requires` are assumed. The call is in a loop that is left by an `exit`.
/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "Contract.core.st",
  "declarations": [],
  "graphs": [
    {
      "name": "Dec",
      "variables": [
        {"name": "n", "sort": "Int"},
        {"name": "m", "sort": "Int"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "start#1"},
        {"id": "$__s2u_l$_1"},
        {"id": "exit"},
        {"id": "error#0", "error": {"label": "less", "kind": "ensures", "range": {"startLine": 6, "startColumn": 3, "endLine": 6, "endColumn": 32}}}
      ],
      "edges": [
        {"from": "start", "to": "start#1", "assume": "(> n 0)", "range": {"startLine": 4, "startColumn": 3, "endLine": 4, "endColumn": 32}},
        {"from": "start#1", "to": "$__s2u_l$_1", "assume": "(< n 100)", "range": {"startLine": 5, "startColumn": 3, "endLine": 5, "endColumn": 41}},
        {"from": "$__s2u_l$_1", "to": "exit", "assign": {"variable": "m", "term": "(- n 1)"}, "range": {"startLine": 8, "startColumn": 3, "endLine": 8, "endColumn": 22}},
        {"from": "exit", "to": "error#0", "assume": "(not (< m n))", "range": {"startLine": 6, "startColumn": 3, "endLine": 6, "endColumn": 32}}
      ]
    },
    {
      "name": "Loop",
      "variables": [
        {"name": "k", "sort": "Int"},
        {"name": "r", "sort": "Int"},
        {"name": "$__callElimTmp_arg_0", "sort": "Int"},
        {"name": "$__callElimTmp_r_1", "sort": "Int"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "$__s2u_blk$_6"},
        {"id": "$__s2u_loop_entry$_2", "loopHead": true},
        {"id": "$__s2u_ite$_5"},
        {"id": "$__s2u_l$_3"},
        {"id": "$__s2u_l$_3#1"},
        {"id": "$__s2u_l$_3#2"},
        {"id": "$__s2u_l$_3#3"},
        {"id": "$__s2u_l$_3#4"},
        {"id": "$__s2u_l$_3#5"},
        {"id": "$__s2u_l$_3#6"},
        {"id": "$__s2u_l$_1"},
        {"id": "exit"},
        {"id": "error#0", "error": {"label": "pos_2", "kind": "requires", "range": {"startLine": 16, "startColumn": 7, "endLine": 16, "endColumn": 26}}},
        {"id": "error#1", "error": {"label": "nonpos", "kind": "assert", "range": {"startLine": 19, "startColumn": 3, "endLine": 19, "endColumn": 33}}}
      ],
      "edges": [
        {"from": "start", "to": "$__s2u_blk$_6", "assume": "true"},
        {"from": "$__s2u_blk$_6", "to": "$__s2u_loop_entry$_2", "assign": {"variable": "r", "term": "k"}, "range": {"startLine": 12, "startColumn": 3, "endLine": 12, "endColumn": 10}},
        {"from": "$__s2u_loop_entry$_2", "to": "$__s2u_ite$_5", "assume": "true", "range": {"startLine": 14, "startColumn": 12, "endLine": 14, "endColumn": 16}},
        {"from": "$__s2u_loop_entry$_2", "to": "$__s2u_l$_1", "assume": "(not true)", "range": {"startLine": 14, "startColumn": 12, "endLine": 14, "endColumn": 16}},
        {"from": "$__s2u_ite$_5", "to": "$__s2u_l$_1", "assume": "(<= r 0)", "range": {"startLine": 15, "startColumn": 11, "endLine": 15, "endColumn": 23}},
        {"from": "$__s2u_ite$_5", "to": "$__s2u_l$_3", "assume": "(not (<= r 0))", "range": {"startLine": 15, "startColumn": 11, "endLine": 15, "endColumn": 23}},
        {"from": "$__s2u_l$_3", "to": "$__s2u_l$_3#1", "assign": {"variable": "$__callElimTmp_arg_0", "term": "r"}, "range": {"startLine": 16, "startColumn": 7, "endLine": 16, "endColumn": 26}},
        {"from": "$__s2u_l$_3#1", "to": "$__s2u_l$_3#2", "assign": {"variable": "$__callElimTmp_r_1", "term": "r"}, "range": {"startLine": 16, "startColumn": 7, "endLine": 16, "endColumn": 26}},
        {"from": "$__s2u_l$_3#2", "to": "error#0", "assume": "(not (> $__callElimTmp_arg_0 0))", "range": {"startLine": 16, "startColumn": 7, "endLine": 16, "endColumn": 26}},
        {"from": "$__s2u_l$_3#2", "to": "$__s2u_l$_3#3", "assume": "true"},
        {"from": "$__s2u_l$_3#3", "to": "$__s2u_l$_3#4", "assume": "(> $__callElimTmp_arg_0 0)", "range": {"startLine": 16, "startColumn": 7, "endLine": 16, "endColumn": 26}},
        {"from": "$__s2u_l$_3#4", "to": "$__s2u_l$_3#5", "assume": "(< $__callElimTmp_arg_0 100)", "range": {"startLine": 5, "startColumn": 3, "endLine": 5, "endColumn": 41}},
        {"from": "$__s2u_l$_3#5", "to": "$__s2u_l$_3#6", "havoc": ["r"], "range": {"startLine": 16, "startColumn": 7, "endLine": 16, "endColumn": 26}},
        {"from": "$__s2u_l$_3#6", "to": "$__s2u_loop_entry$_2", "assume": "(< r $__callElimTmp_arg_0)", "range": {"startLine": 16, "startColumn": 7, "endLine": 16, "endColumn": 26}, "abstraction": "a call is replaced by the contract of the callee"},
        {"from": "$__s2u_l$_1", "to": "error#1", "assume": "(not (<= r 0))", "range": {"startLine": 19, "startColumn": 3, "endLine": 19, "endColumn": 33}},
        {"from": "$__s2u_l$_1", "to": "exit", "assume": "true"}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "Contract.core.st" "program Core;
procedure Dec(n : int, out m : int)
spec {
  requires [pos]: int.gt(n, 0);
  free requires [small]: int.lt(n, 100);
  ensures [less]: int.lt(m, n);
}
{ m := int.sub(n, 1); };

procedure Loop(k : int, out r : int)
{
  r := k;
  done: {
    while (true) {
      if (int.le(r, 0)) { exit done; }
      call Dec(r, out r);
    }
  }
  assert [nonpos]: int.le(r, 0);
};
"

/-! ## Declarations

Functions, types, datatypes, axioms and `distinct` declarations become SMT-LIB declarations and
axioms, as `strata verify` encodes them. A graph has the axioms of the functions and the
axioms and `distinct` declarations declared before it. -/

/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "Function.core.st",
  "declarations": [
    "(define-fun f.0 ((x Int)) Int (+ x 1))"
  ],
  "graphs": [
    {
      "name": "P",
      "variables": [
        {"name": "y", "sort": "Int"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "$__s2u_l$_1"},
        {"id": "exit"}
      ],
      "edges": [
        {"from": "start", "to": "$__s2u_l$_1", "assume": "true"},
        {"from": "$__s2u_l$_1", "to": "exit", "assign": {"variable": "y", "term": "(f.0 1)"}, "range": {"startLine": 3, "startColumn": 28, "endLine": 3, "endColumn": 38}}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "Function.core.st" "program Core;
function f(x : int) : int { int.add(x, 1) }
procedure P(out y : int) { y := f(1); };
"

/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "Axiom.core.st",
  "declarations": [
    "(declare-const c Int)",
    "(declare-const d Int)"
  ],
  "graphs": [
    {
      "name": "before",
      "variables": [],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "error#0", "error": {"label": "before", "kind": "lemma", "range": {"startLine": 4, "startColumn": 1, "endLine": 4, "endColumn": 30}}}
      ],
      "edges": [
        {"from": "start", "to": "error#0", "assume": "(not (> c 0))", "range": {"startLine": 4, "startColumn": 1, "endLine": 4, "endColumn": 30}}
      ]
    },
    {
      "name": "after",
      "variables": [],
      "axioms": [
        "(> c 0)",
        "(distinct c d)"
      ],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "error#0", "error": {"label": "after", "kind": "lemma", "range": {"startLine": 7, "startColumn": 1, "endLine": 7, "endColumn": 29}}}
      ],
      "edges": [
        {"from": "start", "to": "error#0", "assume": "(not (> c 0))", "range": {"startLine": 7, "startColumn": 1, "endLine": 7, "endColumn": 29}}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "Axiom.core.st" "program Core;
const c : int;
const d : int;
lemma [before]: int.gt(c, 0);
axiom [a]: int.gt(c, 0);
distinct [cd]: [c, d];
lemma [after]: int.gt(c, 0);
"

/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "Datatype.core.st",
  "declarations": [
    "(declare-sort T 0)",
    "(declare-datatype IntList ( (Nil) (Cons (IntList..hd Int) (IntList..tl IntList))))",
    "(declare-fun IntList..adtRank (IntList) Int)",
    "(declare-const |$__def#len| Bool)",
    "(declare-fun len (IntList) Int)"
  ],
  "graphs": [
    {
      "name": "len_terminates_0",
      "variables": [],
      "axioms": [
        "(=> |$__def#len| (= (len (as Nil IntList)) 0))",
        "(=> |$__def#len| (forall (($__bv0 Int) ($__bv1 IntList)) (! (= (len ((as Cons IntList) $__bv0 $__bv1)) (+ 1 (len $__bv1))) :pattern ((len ((as Cons IntList) $__bv0 $__bv1))))))"
      ],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "error#0", "error": {"label": "len_terminates_0", "kind": "lemma", "range": {"startLine": 3, "startColumn": 1, "endLine": 4, "endColumn": 72}}}
      ],
      "edges": [
        {"from": "start", "to": "error#0", "assume": "(not (forall ((xs IntList)) (=> (forall ((x IntList)) (! (>= (IntList..adtRank x) 0) :pattern ((IntList..adtRank x)))) (=> (forall ((hd Int) (tl IntList)) (! (< (IntList..adtRank tl) (IntList..adtRank ((as Cons IntList) hd tl))) :pattern ((IntList..adtRank ((as Cons IntList) hd tl))))) (=> (forall ((x IntList)) (! (=> (not ((_ is Nil) x)) (>= (IntList..adtRank x) 1)) :pattern ((IntList..adtRank x)))) (=> (not ((_ is Nil) xs)) (< (IntList..adtRank (IntList..tl xs)) (IntList..adtRank xs))))))))", "range": {"startLine": 3, "startColumn": 1, "endLine": 4, "endColumn": 72}}
      ]
    },
    {
      "name": "len_body_calls_IntList..tl_0",
      "variables": [],
      "axioms": [
        "(=> |$__def#len| (= (len (as Nil IntList)) 0))",
        "(=> |$__def#len| (forall (($__bv0 Int) ($__bv1 IntList)) (! (= (len ((as Cons IntList) $__bv0 $__bv1)) (+ 1 (len $__bv1))) :pattern ((len ((as Cons IntList) $__bv0 $__bv1))))))"
      ],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "error#0", "error": {"label": "len_body_calls_IntList..tl_0", "kind": "lemma", "range": {"startLine": 3, "startColumn": 1, "endLine": 4, "endColumn": 72}}}
      ],
      "edges": [
        {"from": "start", "to": "error#0", "assume": "(not (forall ((xs IntList)) (=> (not ((_ is Nil) xs)) ((_ is Cons) xs))))", "range": {"startLine": 3, "startColumn": 1, "endLine": 4, "endColumn": 72}}
      ]
    },
    {
      "name": "P",
      "variables": [
        {"name": "t", "sort": "T"},
        {"name": "r", "sort": "Int"}
      ],
      "axioms": [
        "(=> |$__def#len| (= (len (as Nil IntList)) 0))",
        "(=> |$__def#len| (forall (($__bv0 Int) ($__bv1 IntList)) (! (= (len ((as Cons IntList) $__bv0 $__bv1)) (+ 1 (len $__bv1))) :pattern ((len ((as Cons IntList) $__bv0 $__bv1))))))"
      ],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "$__s2u_l$_1"},
        {"id": "exit"},
        {"id": "error#0", "error": {"label": "two", "kind": "ensures", "range": {"startLine": 7, "startColumn": 8, "endLine": 7, "endColumn": 30}}}
      ],
      "edges": [
        {"from": "start", "to": "$__s2u_l$_1", "assume": "true"},
        {"from": "$__s2u_l$_1", "to": "exit", "assign": {"variable": "r", "term": "(len ((as Cons IntList) 1 ((as Cons IntList) 2 (as Nil IntList))))"}, "range": {"startLine": 8, "startColumn": 3, "endLine": 8, "endColumn": 37}},
        {"from": "exit", "to": "error#0", "assume": "(not (=> |$__def#len| (= r 2)))", "range": {"startLine": 7, "startColumn": 8, "endLine": 7, "endColumn": 30}}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "Datatype.core.st" "program Core;
datatype IntList { Nil(), Cons(hd: int, tl: IntList) };
rec function len (@[cases] xs : IntList) : int
{ if IntList..isNil(xs) then 0 else int.add(1, len(IntList..tl(xs))) };
type T;
procedure P(t : T, out r : int)
spec { ensures [two]: r == 2; }
{ r := len(Cons(1, Cons(2, Nil()))); };
"

/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "String.core.st",
  "declarations": [],
  "graphs": [
    {
      "name": "P",
      "variables": [
        {"name": "s", "sort": "String"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "$__s2u_l$_1"},
        {"id": "exit"},
        {"id": "error#0", "error": {"label": "s", "kind": "assert", "range": {"startLine": 2, "startColumn": 27, "endLine": 2, "endColumn": 79}}}
      ],
      "edges": [
        {"from": "start", "to": "$__s2u_l$_1", "assume": "true"},
        {"from": "$__s2u_l$_1", "to": "error#0", "assume": "(not (>= (str.len (|str.++| s \"ab\")) 2))", "range": {"startLine": 2, "startColumn": 27, "endLine": 2, "endColumn": 79}},
        {"from": "$__s2u_l$_1", "to": "exit", "assume": "true"}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "String.core.st" "program Core;
procedure P(s : string) { assert [s]: int.ge(str.len(str.concat(s, \"ab\")), 2); };
"

/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "Polymorphic.core.st",
  "declarations": [
    "(declare-sort $__opaque_P_a_0 0)"
  ],
  "graphs": [
    {
      "name": "P",
      "variables": [
        {"name": "x", "sort": "$__opaque_P_a_0"},
        {"name": "y", "sort": "$__opaque_P_a_0"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "$__s2u_l$_1"},
        {"id": "exit"},
        {"id": "error#0", "error": {"label": "r", "kind": "assert", "range": {"startLine": 2, "startColumn": 32, "endLine": 2, "endColumn": 51}}}
      ],
      "edges": [
        {"from": "start", "to": "$__s2u_l$_1", "assume": "true"},
        {"from": "$__s2u_l$_1", "to": "error#0", "assume": "(not (= x y))", "range": {"startLine": 2, "startColumn": 32, "endLine": 2, "endColumn": 51}},
        {"from": "$__s2u_l$_1", "to": "exit", "assume": "true"}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "Polymorphic.core.st" "program Core;
procedure P<a>(x : a, y : a) { assert [r]: x == y; };
"

/-! ## Names

Sibling declarations of one name are renamed apart before the body is lowered, as for the
passive VC generator, since their types may differ. A polymorphic lemma gets a declared sort for
its type parameter. -/

/--
info: declarations: 0
graph P: 0 axioms, variables [r : Int, x : Int, x$u : Bool]
-/
#guard_msgs in
#eval run "TwoTypes.core.st" (summary := true) "program Core;
procedure P(out r : int) {
  r := 0;
  if (true) { var x : int := 1; r := x; }
  if (true) { var x : bool := true; assert [b]: x; }
};
"

/--
info: declarations: 1
graph refl: 0 axioms, variables []
-/
#guard_msgs in
#eval run "PolyLemma.core.st" (summary := true) "program Core;
lemma [refl] <a>: forall x : a :: x == x;
"

/-! ## Cover

A `cover` becomes a cover location, which needs version 2 of the format. -/

/--
info: {
  "format": "cfg-smt",
  "version": 2,
  "source": "Cover.core.st",
  "declarations": [],
  "graphs": [
    {
      "name": "P",
      "variables": [
        {"name": "x", "sort": "Int"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "$__s2u_l$_1"},
        {"id": "exit"},
        {"id": "cover#0", "cover": {"label": "c", "range": {"startLine": 2, "startColumn": 24, "endLine": 2, "endColumn": 48}}}
      ],
      "edges": [
        {"from": "start", "to": "$__s2u_l$_1", "assume": "true"},
        {"from": "$__s2u_l$_1", "to": "cover#0", "assume": "(> x 0)", "range": {"startLine": 2, "startColumn": 24, "endLine": 2, "endColumn": 48}},
        {"from": "$__s2u_l$_1", "to": "exit", "assume": "true"}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "Cover.core.st" "program Core;
procedure P(x : int) { cover [c]: int.gt(x, 0); };
"

/-! ## The heap API

With `heapApi`, the heap API is elaborated to ordinary Core, as for `strata verify --heap-api on`,
and its declarations are exported like any other. -/

/--
info: declarations: 15
graph check: 2 axioms, variables [h : Heap, A : Locs, B : Locs]
-/
#guard_msgs in
#eval run "FootprintUnion.core.st" (heapApi := true) (summary := true) "program Core;
procedure check(inout h : Heap, A : Locs, B : Locs) {
  assert [commutes]: Locs.union(A,B) == Locs.union(B,A);
};
"

/-! ## Rejected input -/


/--
info: input error: TypeError.core.st(2, (23-45)) ❌ Type checking error.
Procedure 'P': Impossible to unify int with bool.
-/
#guard_msgs in
#eval run "TypeError.core.st" "program Core;
procedure P(x : int) { assert [t]: x == true; };
"

end

/-! ## Expressions without an SMT encoding

As `strata verify` fails only the obligations it cannot encode, the export over-approximates only
the edges that need an expression without an SMT encoding, and marks them with `abstraction`. -/

/--
info: declarations: 0
graph P: 0 axioms, variables [x : Int]
  $__s2u_l$_1 -> error#0: no SMT encoding: Natural numbers expected as indices for re.loop.
-/
#guard_msgs in
#eval run "Unencodable.core.st" (summary := true) (approximations := true) "program Core;
function rep(n : int) : regex { re.loop(str.to.re(\"a\"), 1, n) }
procedure P(x : int) {
  assert [a]: str.in.re(\"aa\", rep(2));
  assert [b]: x == x;
};
"

-- An axiom without an SMT encoding is left out of the axioms of the graphs it holds in, and each
-- of them starts with an edge that says so.
/--
info: declarations: 0
graph P: 0 axioms, variables [x : Int]
  start' -> start: an axiom that holds here has no SMT encoding: Natural numbers expected as indices for re.loop.
-/
#guard_msgs in
#eval run "UnencodableAxiom.core.st" (summary := true) (approximations := true) "program Core;
function rep(n : int) : regex { re.loop(str.to.re(\"a\"), 1, n) }
axiom [ax]: str.in.re(\"a\", rep(1));
procedure P(x : int) {
  assert [b]: x == x;
};
"

-- A block of a `cfg` body may be named like the locations the export adds before and after the
-- body.
/--
info: {
  "format": "cfg-smt",
  "version": 1,
  "source": "BlockNamedStart.core.st",
  "declarations": [],
  "graphs": [
    {
      "name": "P",
      "variables": [
        {"name": "y", "sort": "Int"}
      ],
      "axioms": [],
      "initial": "start'",
      "locations": [
        {"id": "start'"},
        {"id": "start"},
        {"id": "exit"}
      ],
      "edges": [
        {"from": "start'", "to": "start", "assume": "true"},
        {"from": "start", "to": "exit", "assign": {"variable": "y", "term": "0"}, "range": {"startLine": 5, "startColumn": 5, "endLine": 5, "endColumn": 12}}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "BlockNamedStart.core.st" "program Core;
procedure P(out y : int)
cfg start {
  start: {
    y := 0;
    goto done;
  }
  done: {
    return;
  }
};
"

-- The invariants of an unreachable block are not read, as `strata verify --vcgen symexec` never
-- enters the block; here one is a string rather than an expression.
/--
info: declarations: 0
graph P: 0 axioms, variables [y : Int]
-/
#guard_msgs in
#eval run "UnreachableInvariant.core.st" (summary := true) "program Core;
procedure P(out y : int)
spec { ensures [y0]: (y == 0); }
cfg entry {
  entry: { y := 0; goto done; }
  @[loopInvariant = \"y >= 0\"]
  dead: { goto done; }
  done: { return; }
};
"

/-! ## Checks whose models may be spurious

Lambda lifting marks a check that quantifies over a function type, since a solver's model may
hold only some of its functions, and `strata verify` reports its counterexamples as unknown. The
export marks the run with `abstraction`: in a procedure the marker's edge, in a lemma an edge
before the check. -/

/--
info: declarations: 0
graph P: 0 axioms, variables []
  $__s2u_l$_1 -> $__s2u_l$_1#1: a model may hold only some of the functions of a function type (spurious models)
-/
#guard_msgs in
#eval run "SpuriousAssume.core.st" (summary := true) (approximations := true) "program Core;
procedure P() {
  assume [h]: forall f : int -> int :: exists n : int :: f(n) == 0;
  assert [a]: false;
};
"

-- A lemma's outermost universal binders do not mark it: `strata verify` states it over free
-- variables in their place, which a model gives real functions.
/--
info: declarations: 0
graph lead: 0 axioms, variables []
graph inner: 0 axioms, variables []
  start -> start#0: a model may hold only some of the functions of a function type (spurious models)
-/
#guard_msgs in
#eval run "SpuriousLemma.core.st" (summary := true) (approximations := true) "program Core;
lemma [lead]: forall f : int -> int :: f(0) == f(0);
lemma [inner]: exists n : int :: forall f : int -> int :: f(n) == f(n);
"

/-! ## A cover no run reaches

The lowering of a structured body leaves out what follows an `exit`. A cover there fails in
`strata verify`, so its cover location is kept, with no edge into it. -/

/--
info: {
  "format": "cfg-smt",
  "version": 2,
  "source": "DeadCover.core.st",
  "declarations": [],
  "graphs": [
    {
      "name": "P",
      "variables": [
        {"name": "x", "sort": "Int"},
        {"name": "r", "sort": "Int"}
      ],
      "axioms": [],
      "initial": "start",
      "locations": [
        {"id": "start"},
        {"id": "exit"},
        {"id": "cover#0", "cover": {"label": "skc", "range": {"startLine": 3, "startColumn": 36, "endLine": 3, "endColumn": 54}}}
      ],
      "edges": [
        {"from": "start", "to": "exit", "assume": "true"}
      ]
    }
  ]
}
-/
#guard_msgs in
#eval run "DeadCover.core.st" "program Core;
procedure P(x : int, out r : int) {
  b: { exit b; assert [sk]: false; cover [skc]: true; }
};
"

/-! ## Which definitions a check assumes

The equations of a recursive function that does not terminate can contradict each other. As in
`strata verify`, they must not prove the function's own termination lemma, nor a check that does
not depend on the function. Each function's equations hold only under a guard, a Boolean constant
that the edges depending on the function assume. -/

/-- Export the Core program `text` and print, for each graph, its axioms up to the equations' text
    and the formulas of its edges to error locations with the guards they assume. -/
private meta def runGuards (text : String) : IO Unit := do
  let name := "Guards.core.st"
  let fm ← StrataDDM.DialectFileMap.new Strata.Cli.baseDialects
  let ictx := Lean.Parser.mkInputContext text name
  match ← StrataDDM.readStrataText fm name text.toUTF8 with
  | .dialect _ => throw (IO.userError "not a program")
  | .program pgm =>
    let .ok json ← CoreToCfg.exportProgram pgm ictx name | throw (IO.userError "not exported")
    let .ok j := Lean.Json.parse json | throw (IO.userError "not JSON")
    let arr (j : Lean.Json) (k : String) := (j.getObjValD k).getArr?.toOption.getD #[]
    let str (j : Lean.Json) (k : String) := (j.getObjValD k).getStr?.toOption.getD "?"
    -- The functions whose guards occur in `t`.
    let guards (t : String) : List String :=
      ((t.splitOn "|$__def#").drop 1).map fun u => (u.splitOn "|").headD "?"
    for g in arr j "graphs" do
      let axioms := (arr g "axioms").toList.map fun a => a.getStr?.toOption.getD "?"
      let (eqs, facts) := axioms.partition (·.startsWith "(=> |$__def#")
      IO.println s!"{str g "name"}: equations of {(eqs.flatMap guards).eraseDups}, facts {facts}"
      for l in arr g "locations" do
        if let .ok e := l.getObjVal? "error" then
          for d in arr g "edges" do
            if str d "to" == str l "id" then
              IO.println s!"  {str e "label"}: {guards (str d "assume")}"
      -- The other edges with a guard.
      for d in arr g "edges" do
        unless (str d "to").startsWith "error#" || (guards (str d "assume")).isEmpty do
          IO.println s!"  {str d "from"} -> {str d "to"}: {guards (str d "assume")}"

-- `g` does not terminate. Only `late` depends on it.
/--
info: early: equations of [g], facts []
  early: []
g_terminates_0: equations of [g], facts []
  g_terminates_0: []
late: equations of [g], facts []
  late: [g]
-/
#guard_msgs in
#eval runGuards "program Core;
const c : int;
lemma [early]: int.lt(c, c);
datatype Nat0 { Z(), S(p: Nat0) };
rec function g(@[cases] n : Nat0) : int
{
  int.add(g(n), 1)
};
lemma [late]: g(Z()) == int.add(g(Z()), 1);
"

/--
info: bad2_terminates_0: equations of [bad2], facts []
  bad2_terminates_0: []
P: equations of [bad2], facts []
  vac2: [bad2]
Unrelated: equations of [bad2], facts []
  unrelated: []
-/
#guard_msgs in
#eval runGuards "program Core;
datatype MyNat { Zero(), Succ(pred: MyNat) };
rec function bad2 (@[cases] n : MyNat) : int
{
  if MyNat..isZero(n) then 0 else int.add(bad2(n), 1)
};
procedure P(m : MyNat)
{
  assert [vac2]: int.lt(bad2(m), bad2(m));
};
procedure Unrelated(z : int)
{
  assert [unrelated]: int.lt(z, z);
};
"

/--
info: g_terminates_0: equations of [g], facts []
  g_terminates_0: []
P: equations of [g], facts []
  bogus: [g]
-/
#guard_msgs in
#eval runGuards "program Core;
datatype Tree { Leaf(v: int), Node(l: Tree) };
rec function g (@[cases] t : Tree, k : int) : bool
{
  !(forall y : int :: if y == int.add(k, 1) then g(t, k) else true)
};
procedure P()
{
  assert [bogus]: g(Leaf(1), 0) && !(g(Leaf(1), 0));
};
"

-- Mutual recursion that does not terminate: no termination lemma assumes the equations of either
-- function. The equations of `a` do not apply `b`, as they are folded, so `onA` needs no others.
/--
info: a_terminates_0: equations of [a], facts []
  a_terminates_0: []
b_terminates_0: equations of [a], facts []
  b_terminates_0: []
onA: equations of [a], facts []
  onA: [a]
other: equations of [a], facts []
  other: []
-/
#guard_msgs in
#eval runGuards "program Core;
datatype N { Z(), S(p: N) };
rec function a(@[cases] n : N) : int { int.add(b(n), 1) }
function b(@[cases] n : N) : int { int.add(a(n), 1) };
lemma [onA]: a(Z()) == 0;
lemma [other]: 0 == 1;
"

-- Mutual recursion where the equations of each function apply the other: a check on one assumes
-- the equations of both.
/--
info: even_terminates_0: equations of [odd, even], facts []
  even_terminates_0: []
odd_terminates_0: equations of [odd, even], facts []
  odd_terminates_0: []
even_body_calls_N..p_0: equations of [odd, even], facts []
  even_body_calls_N..p_0: []
odd_body_calls_N..p_0: equations of [odd, even], facts []
  odd_body_calls_N..p_0: []
onEven: equations of [odd, even], facts []
  onEven: [even, odd]
other: equations of [odd, even], facts []
  other: []
-/
#guard_msgs in
#eval runGuards "program Core;
datatype N { Z(), S(p: N) };
rec function even(@[cases] n : N) : bool { if N..isZ(n) then true else odd(N..p(n)) }
function odd(@[cases] n : N) : bool { if N..isZ(n) then false else even(N..p(n)) };
lemma [onEven]: forall n : N :: even(S(S(n))) == even(n);
lemma [other]: 0 == 1;
"

-- Through a function that is not recursive (`twice`); a termination lemma that uses an earlier
-- recursive function (`h` with the measure `size`); a fact that uses one: it holds in `after`, with the
-- equations, but not in `before`.
/--
info: size_terminates_0: equations of [size], facts []
  size_terminates_0: []
size_body_calls_N..p_0: equations of [size], facts []
  size_body_calls_N..p_0: []
h_terminates_0: equations of [size], facts []
  h_terminates_0: [size]
h_terminates_1: equations of [size], facts []
  h_terminates_1: [size]
h_body_calls_N..p_0: equations of [size], facts []
  h_body_calls_N..p_0: []
viaTwice: equations of [size], facts []
  viaTwice: [size]
before: equations of [size], facts []
  before: []
after: equations of [size], facts [(= (size c) 3), |$__def#size|]
  after: []
-/
#guard_msgs in
#eval runGuards "program Core;
datatype N { Z(), S(p: N) };
rec function size(@[cases] n : N) : int
{ if N..isZ(n) then 0 else int.add(1, size(N..p(n))) };
function twice(n : N) : int { int.mul(2, size(n)) }
rec function h(@[cases] n : N, k : int) : int
  decreases size(n)
{ if N..isZ(n) then k else h(N..p(n), k) };
lemma [viaTwice]: forall n : N :: int.le(0, twice(n));
const c : N;
lemma [before]: 0 == 1;
axiom [sizeC]: size(c) == 3;
lemma [after]: 0 == 1;
"

-- `count` has no equations and is unfolded where its argument is a value, which leaves an application
-- of `size`: the check needs the equations of `size`.
/--
info: size_terminates_0: equations of [size], facts []
  size_terminates_0: []
size_body_calls_N..p_0: equations of [size], facts []
  size_body_calls_N..p_0: []
count_terminates_0: equations of [size], facts []
  count_terminates_0: []
count_terminates_1: equations of [size], facts []
  count_terminates_1: []
P: equations of [size], facts []
  unfolded: [size]
  onlyCount: [size]
-/
#guard_msgs in
#eval runGuards "program Core;
datatype N { Z(), S(p: N) };
rec function size(@[cases] n : N) : int
{ if N..isZ(n) then 0 else int.add(1, size(N..p(n))) };
rec function count(i : int, n : N) : int
  decreases i
{ if int.le(i, 0) then size(n) else count(int.sub(i, 1), n) };
procedure P(m : N)
{
  assert [unfolded]: count(2, m) == size(m);
  assert [onlyCount]: int.le(0, count(2, m));
};
"

-- In one procedure: a check assumes the equations of `g` from the first assumption or check on its
-- path that depends on `g`. An assignment assumes nothing; a check that reads the variable does,
-- also through another variable, until the variable is overwritten.
/--
info: g_terminates_0: equations of [g], facts []
  g_terminates_0: []
Checks: equations of [g], facts []
  unrelated: []
  direct: [g]
  unrelatedAfter: []
Assigns: equations of [g], facts []
  notRead: []
  read: [g]
  readThroughY: [g]
  overwritten: []
  havocked: []
Assumes: equations of [g], facts []
  afterAssume: []
  $__s2u_l$_1 -> $__s2u_l$_1#1: [g]
Branch: equations of [g], facts []
  other: []
  joined: [g]
Loop: equations of [g], facts []
  inv: [g]
  counter: []
-/
#guard_msgs in
#eval runGuards "program Core;
datatype N { Z(), S(p: N) };
rec function g(@[cases] n : N) : int { int.add(g(n), 1) };
procedure Checks(m : N, z : int)
{
  assert [unrelated]: int.lt(z, z);
  assert [direct]: g(m) == 0;
  assert [unrelatedAfter]: int.lt(z, z);
};
procedure Assigns(m : N, z : int)
{
  var x : int := g(m);
  var y : int := x;
  assert [notRead]: int.lt(z, z);
  assert [read]: x == 0;
  assert [readThroughY]: y == 0;
  x := 1;
  assert [overwritten]: x == 0;
  havoc y;
  assert [havocked]: y == 0;
};
procedure Assumes(m : N, z : int)
{
  assume [g0]: g(m) == 0;
  assert [afterAssume]: int.lt(z, z);
};
procedure Branch(m : N, z : int)
{
  var x : int := 0;
  if (int.lt(z, 0)) { x := g(m); } else { assert [other]: x == 0; }
  assert [joined]: x == 0;
};
procedure Loop(m : N, z : int)
{
  var x : int := 0;
  var y : int := 0;
  var i : int := 0;
  while (int.lt(i, z))
    invariant [inv]: int.le(0, y)
  {
    y := x;
    x := g(m);
    i := int.add(i, 1);
  }
  assert [counter]: int.lt(i, i);
};
"

/-! ## Recursive functions without an SMT definition

A recursive function with a body and no per-constructor axioms is uninterpreted in the SMT
encoding, as in `strata verify`, whose evaluator unfolds a call of one only on arguments that are
values. The export unfolds such calls too (`lit`), and marks an edge that still applies the function,
or a function whose body applies it (`b`), with `abstraction` (`sym`). -/

/--
info: declarations: 3
graph a_terminates_0: 0 axioms, variables []
graph a_terminates_1: 0 axioms, variables []
graph b_terminates_0: 0 axioms, variables []
graph b_terminates_1: 0 axioms, variables []
graph Q: 0 axioms, variables [x : Int]
  exit -> error#1: it applies 'a', which depends on a recursive function without an SMT definition (strata verify unfolds one only on values)
  exit -> error#2: it applies 'c', which depends on a recursive function without an SMT definition (strata verify unfolds one only on values)
-/
#guard_msgs in
#eval run "RecUndefined.core.st" (summary := true) (approximations := true) "program Core;
rec function a(n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else int.add(1, b(int.sub(n, 1))) }
function b(n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else a(int.sub(n, 1)) };
function c(n : int) : int { int.add(b(n), 1) }
procedure Q(x : int) spec {
  requires int.le(0, x);
  ensures [lit]: a(4) == 2;
  ensures [sym]: int.le(0, a(int.add(x, 1)));
  ensures [viaC]: int.le(1, c(x));
} { };
"

-- An axiom is not unfolded, as in `strata verify`: unfolded, `sumTo(3) == 7` would be `false`
-- and the lemma would hold.
/--
info: declarations: 1
graph sumTo_terminates_0: 0 axioms, variables []
graph sumTo_terminates_1: 0 axioms, variables []
graph lc: 1 axioms, variables []
-/
#guard_msgs in
#eval run "RecAxiom.core.st" (summary := true) (approximations := true) "program Core;
rec function sumTo(n : int) : int
  decreases n
{ if int.le(n, 0) then 0 else int.add(n, sumTo(int.sub(n, 1))) };
axiom [bad]: sumTo(3) == 7;
lemma [lc]: int.gt(1, 2);
"

/-! ## Strings without range constraints

The string rewrite keeps a `cpString` value within its encoding only where a binder introduces
it, and flags each check whose query holds a value no constraint reaches: `strata verify` reports
its counterexamples as unknown. The result of a function with no body is a string of its type, so
the export gives such a function the axiom that its results are encodings, and `spurious` holds.
A term with no exact translation (`cpstr.to_int`, read through `StringsToSmt.Abs.0`) has no such
axiom, so the edge into a check reading one is marked (`abs`). -/

/--
info: declarations: 2
graph S: 1 axioms, variables [s : String, n : Int]
  $__s2u_l$_1#3 -> error#2: a string value may lie outside the encoding of its type (strings without range constraints)
-/
#guard_msgs in
#eval run "UnconstrainedString.core.st" (summary := true) (approximations := true) "program Core;
function g(n : int) : cpString;
procedure S(s : cpString, n : int) {
  assert [spurious]: cpstr.len(g(0)) == 0 ==> g(0) == cp\"\";
  assert [bound]: cpstr.len(s) == 0 ==> s == cp\"\";
  assert [abs]: int.le(n, cpstr.to_int(s));
};
"

-- The lowering builds the checks of a loop's invariants and measure after the string rewrite,
-- which flags them through an assertion it adds to the loop body first (`withLoopProbes`). In
-- `L` the invariant reads a term with no exact translation, so its check is marked; in `M` it
-- does not.
/--
info: declarations: 1
graph L: 0 axioms, variables [s : String, n : Int, i : Int]
  $__s2u_loop_entry$_1 -> error#0: a string value may lie outside the encoding of its type (strings without range constraints)
graph M: 0 axioms, variables [s : String, i : Int]
-/
#guard_msgs in
#eval run "LoopString.core.st" (summary := true) (approximations := true) "program Core;
procedure L(s : cpString, n : int) {
  var i : int := 0;
  while (int.lt(i, 3))
    invariant [inv]: int.le(n, cpstr.to_int(s)) || int.ge(i, 0)
  { i := int.add(i, 1); }
};
procedure M(s : cpString) {
  var i : int := 0;
  while (int.lt(i, 3))
    invariant [plain]: int.ge(i, 0)
  { i := int.add(i, 1); }
};
"

-- The checks of a loop's measure are marked in the same way. They are in the loop body, after the
-- loop condition; for `while *` they are on the branch that enters the body. The second loop does
-- not take the number 0, whose label the program uses itself.
/--
info: declarations: 1
graph L: 0 axioms, variables [s : String, i : Int, $__loop_measure_loop_1 : Int]
  $__s2u_l$_2#1 -> error#0: a string value may lie outside the encoding of its type (strings without range constraints)
  $__s2u_l$_2#3 -> error#1: a string value may lie outside the encoding of its type (strings without range constraints)
graph M: 0 axioms, variables [n : Int, i : Int, $__s2u_nondet_loop$_3 : Bool, $__loop_measure_loop_2 : Int]
-/
#guard_msgs in
#eval run "LoopStringMeasure.core.st" (summary := true) (approximations := true) "program Core;
procedure L(s : cpString) {
  var i : int := 0;
  while (int.lt(i, 3))
    decreases int.sub(cpstr.to_int(s), i)
  { i := int.add(i, 1); }
};
procedure M(n : int) {
  var i : int := 0;
  assert [insertLoopInvAssert_measure_lb_loop_0]: i == 0;
  while *
    decreases int.sub(n, i)
  { i := int.add(i, 1); }
};
"
