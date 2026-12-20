#!/usr/bin/env python3
# Copyright Strata Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Checks a cfg-smt file (docs/CfgExport.md) and runs bounded model checking on it with z3.

For each error location it prints one of
  violated       a run of at most --bound edges reaches it without an `abstraction` edge
  maybe violated such a run exists, but only through an `abstraction` edge
  not reached    no run of at most --bound edges reaches it (this is not a proof)
  unknown        z3 gave up
and for each cover location (version 2) `covered`, `maybe covered`, `not reached` or `unknown` in the same way.
Exit code: 0 if every error location is `not reached` and every cover location `covered`, 1 if an error location is
`violated`, 2 for any other verdict, 3 if the file is malformed.
"""
import argparse
import json
import re
import subprocess
import sys

KINDS = {"assert", "requires", "ensures", "invariant", "measure", "lemma"}
RANGE = {"startLine", "startColumn", "endLine", "endColumn"}
# The fields of each object. A reader rejects a field it does not know, as it may change the meaning.
FIELDS = {"file": {"format", "version", "source", "declarations", "graphs"},
          "graph": {"name", "variables", "axioms", "initial", "locations", "edges"}, "variable": {"name", "sort"},
          "location": {"id", "loopHead", "error", "cover"}, "error": {"label", "kind", "range"},
          "cover": {"label", "range"}, "edge": {"from", "to", "assume", "assign", "havoc", "range", "abstraction"},
          "assign": {"variable", "term"}}


class Malformed(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Malformed(message)


def check_fields(obj, kind, where):
    require(isinstance(obj, dict) and set(obj) <= FIELDS[kind], f"{where}: unknown field in {kind}")


def check_range(owner, where):
    if "range" in owner:
        require(set(owner["range"]) == RANGE, f"{where}: malformed range")
        require(all(type(v) is int and v >= 1 for v in owner["range"].values()), f"{where}: range counts from 1")


def check_graph(graph):
    """The structural rules. Sorts and symbols are checked by z3 when it reads the query."""
    check_fields(graph, "graph", "graph")
    name = graph["name"]
    for v in graph["variables"]:
        check_fields(v, "variable", name)
    ids = [loc["id"] for loc in graph["locations"]]
    variables = [v["name"] for v in graph["variables"]]
    require(len(ids) == len(set(ids)), f"{name}: duplicate location")
    require(len(variables) == len(set(variables)), f"{name}: duplicate variable")
    require(graph["initial"] in ids, f"{name}: unknown initial location")
    errors = {loc["id"] for loc in graph["locations"] if "error" in loc or "cover" in loc}
    for loc in graph["locations"]:
        require(not ("error" in loc and "cover" in loc), f"{name}: error and cover at {loc['id']}")
        check_fields(loc, "location", name)
        for key in ("error", "cover"):
            if key in loc:
                check_fields(loc[key], key, f"{name}, {loc['id']}")
        if "error" in loc:
            require(loc["error"]["kind"] in KINDS, f"{name}: unknown kind at {loc['id']}")
        for target in (loc[k] for k in ("error", "cover") if k in loc):
            require(isinstance(target["label"], str), f"{name}: no label at {loc['id']}")
            check_range(target, f"{name}, {loc['id']}")
    for edge in graph["edges"]:
        where = f"{name}, edge {edge['from']} -> {edge['to']}"
        check_fields(edge, "edge", where)
        if "assign" in edge:
            check_fields(edge["assign"], "assign", where)
        require(edge["from"] in ids and edge["to"] in ids, f"{where}: unknown location")
        require(edge["from"] not in errors, f"{where}: leaves an error or cover location")
        require(len({"assume", "assign", "havoc"} & set(edge)) == 1, f"{where}: not exactly one operation")
        written = edge["havoc"] if "havoc" in edge else [edge["assign"]["variable"]] if "assign" in edge else []
        require(set(written) <= set(variables), f"{where}: unknown variable")
        check_range(edge, where)


def query(declarations, graph, error, bound, with_abstraction):
    """SMT-LIB text that is satisfiable iff a run of at most `bound` edges reaches `error`."""
    number = {loc["id"]: i for i, loc in enumerate(graph["locations"])}
    variables = graph["variables"]

    def var(i, step):
        return f"cfg!v{i}!{step}"

    def at(step, text):
        """`text` with each variable bound to its copy in `step`."""
        bindings = " ".join(f"({v['name']} {var(i, step)})" for i, v in enumerate(variables))
        return f"(let ({bindings}) {text})" if bindings else text

    lines = ["(set-logic ALL)", *declarations]
    lines += [f"(assert {axiom})" for axiom in graph["axioms"]]
    # The unindexed variables are only declared so that z3 rejects one that clashes with a declared function.
    lines += [f"(declare-const {v['name']} {v['sort']})" for v in variables]
    for step in range(bound + 1):
        lines.append(f"(declare-const cfg!pc!{step} Int)")
        lines += [f"(declare-const {var(i, step)} {v['sort']})" for i, v in enumerate(variables)]
    lines.append(f"(assert (= cfg!pc!0 {number[graph['initial']]}))")
    for step in range(bound):
        stay = f"(= cfg!pc!{step} cfg!pc!{step + 1} {number[error]})"
        options = [stay]
        for edge in graph["edges"]:
            if "abstraction" in edge and not with_abstraction:
                continue
            parts = [f"(= cfg!pc!{step} {number[edge['from']]})", f"(= cfg!pc!{step + 1} {number[edge['to']]})"]
            changed = set(edge.get("havoc", []))
            if "assume" in edge:
                parts.append(at(step, edge["assume"]))
            for i, v in enumerate(variables):
                if "assign" in edge and v["name"] == edge["assign"]["variable"]:
                    parts.append(f"(= {var(i, step + 1)} {at(step, edge['assign']['term'])})")
                elif v["name"] not in changed:
                    parts.append(f"(= {var(i, step + 1)} {var(i, step)})")
            options.append(f"(and {' '.join(parts)})")
        lines.append(f"(assert (or {' '.join(options)} false))")
    lines += [f"(assert (= cfg!pc!{bound} {number[error]}))", "(check-sat)"]
    return "\n".join(lines) + "\n"


def z3_testers(text):
    """`((_ is C) t)` as `(is-C t)`: z3 reports `(_ is C)` as ambiguous when `C` belongs to a parametric
    datatype used at two sorts, and accepts its own spelling `is-C`."""
    return re.sub(r"\(\(_ is (\|[^|]*\||[^\s()|]+)\) ",
                  lambda m: f"(|is-{m[1][1:-1]}| " if m[1].startswith("|") else f"(is-{m[1]} ", text)


def solve(text, timeout):
    out = subprocess.run(["z3", "-in", "smtlib2_compliant=true", f"-T:{timeout}"], input=z3_testers(text),
                         capture_output=True, text=True).stdout
    require("(error" not in out, f"z3 rejects the formulas: {out.strip()}")
    return out.split()[-1] if out.split() else "unknown"


def verdict(declarations, graph, target, args, reached="violated"):
    results = [solve(query(declarations, graph, target, args.bound, a), args.timeout) for a in (False, True)]
    if results[0] == "sat":
        return reached
    if results == ["unsat", "unsat"]:
        return "not reached"
    return f"maybe {reached}" if results[1] == "sat" else "unknown"


def main():
    parser = argparse.ArgumentParser(description="Check a cfg-smt file and search for runs to its error locations.")
    parser.add_argument("file")
    parser.add_argument("--bound", type=int, default=20, help="maximal number of edges in a run (default: 20)")
    parser.add_argument("--timeout", type=int, default=60, help="seconds per z3 query (default: 60)")
    args = parser.parse_args()
    verdicts = set()
    try:
        with open(args.file, encoding="utf-8") as f:
            data = json.load(f)
        require(data["format"] == "cfg-smt" and data["version"] in (1, 2), "not a cfg-smt file of version 1 or 2")
        check_fields(data, "file", args.file)
        require(data["version"] == 2 or not any("cover" in loc for g in data["graphs"] for loc in g["locations"]),
                "a cover location in a file of version 1")
        names = [graph["name"] for graph in data["graphs"]]
        require(len(names) == len(set(names)), "duplicate graph")
        for graph in data["graphs"]:
            check_graph(graph)
            for loc in graph["locations"]:
                for key in ("error", "cover"):
                    if key in loc:
                        target = loc[key]
                        result = verdict(data["declarations"], graph, loc["id"], args,
                                         "violated" if key == "error" else "covered")
                        # A cover counts as fine (like an error `not reached`) only when covered.
                        verdicts.add(result if key == "error" else "not reached" if result == "covered"
                                     else f"cover {result}")
                        line = f":{target['range']['startLine']}" if "range" in target else ""
                        print(f"{data['source']}{line}: {graph['name']}: {target.get('kind', 'cover')} "
                              f"[{target['label']}]: {result}")
    except (Malformed, json.JSONDecodeError, KeyError, TypeError) as e:
        print(f"{args.file}: malformed: {type(e).__name__}: {e}", file=sys.stderr)
        return 3
    return 1 if "violated" in verdicts else 2 if verdicts - {"not reached"} else 0


if __name__ == "__main__":
    sys.exit(main())
