#!/usr/bin/env python3
# Copyright Strata Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
"""Tests check_cfg.py on the hand-written graphs and on malformed ones, and, when the environment variable STRATA
names a Strata binary with the `coreToCfg` command (such as `.lake/build/bin/strataLaurel`), that the graphs it
exports from the sources of the hand-written graphs have the same verdicts. Run with `python3 test_check_cfg.py`."""
import copy
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
OK, BAD, MAYBE, COVERED = "not reached", "violated", "maybe violated", "covered"
EXPECTED = {
    "SimpleProc": {"Test_ensures_0": OK, "Test_ensures_1": OK},
    "CountUp": {"reached": OK},
    "CountByTwo": {"nonneg": OK, "reached": BAD},
    "Old": {"incremented": OK, "changed": BAD},
    "Calls": {"bigger": OK, "four": OK, "next": MAYBE},
    "Sorts": {"stored": OK, "wraps": OK, "positive": BAD},
    "Cover": {"positive": COVERED, "dead": OK},
    # The checks of the measure of each loop: it is not negative when an iteration starts, and smaller when it ends.
    "Measure": {f"insertLoopInvAssert_measure_{check}_loop_{loop}": verdict
                for loop, verdicts in enumerate([(OK, OK), (OK, OK), (OK, OK), (BAD, OK), (BAD, OK), (OK, BAD)])
                for check, verdict in zip(("lb", "decrease"), verdicts)},
}
# The exit code of check_cfg.py where `code` does not give it: a cover that is not reached gives 2.
CODES = {"Cover": 2}


def code(name, verdicts):
    return CODES.get(name, 1 if BAD in verdicts.values() else 2 if MAYBE in verdicts.values() else 0)


def load(name):
    return json.loads((HERE / "handwritten" / f"{name}.cfg.json").read_text())


def check(data, *args):
    """Exit code and verdict per label of check_cfg.py, with the arguments `args`, on `data`."""
    with tempfile.NamedTemporaryFile("w", suffix=".cfg.json") as f:
        json.dump(data, f)
        f.flush()
        run = subprocess.run([sys.executable, HERE / "check_cfg.py", *args, f.name], capture_output=True, text=True)
    return run.returncode, dict(re.findall(r"\[(.*)\]: (.*)", run.stdout))


def source(name):
    """The Core program of the hand-written graph `name`."""
    return HERE / ("../../../Examples" if name == "SimpleProc" else "handwritten") / f"{name}.core.st"


class CheckCfgTest(unittest.TestCase):
    def test_handwritten(self):
        self.assertEqual(set(EXPECTED), {p.name.split(".")[0] for p in (HERE / "handwritten").glob("*.cfg.json")})
        for name, verdicts in EXPECTED.items():
            with self.subTest(name):
                self.assertEqual(check(load(name)), (code(name, verdicts), verdicts))

    @unittest.skipUnless(os.environ.get("STRATA"), "STRATA names no Strata binary")
    def test_exported(self):
        for name, verdicts in EXPECTED.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / f"{name}.cfg.json"
                run = subprocess.run([os.environ["STRATA"], "coreToCfg", source(name), "--output", out],
                                     capture_output=True, text=True)
                self.assertEqual(run.returncode, 0, run.stderr)
                # Exported graphs take more edges per statement than the hand-written ones.
                self.assertEqual(check(json.loads(out.read_text()), "--bound", "40"),
                                 (code(name, verdicts), verdicts))

    def test_document_example(self):
        text = (HERE / "../../../docs/CfgExport.md").read_text()
        self.assertEqual(json.loads(re.search(r"```json\n(.*?)```", text, re.S).group(1)), load("CountUp"))

    def test_declarations_and_axioms(self):
        data = load("CountUp")
        data["declarations"] = ["(declare-fun f (Int) Int)"]
        data["graphs"][0]["axioms"] = ["(forall ((i Int)) (= (f i) i))"]
        data["graphs"][0]["edges"][3]["assign"]["term"] = "(f (+ y 1))"
        self.assertEqual(check(data), (0, {"reached": OK}))
        data["graphs"][0]["axioms"] = []
        self.assertEqual(check(data), (1, {"reached": BAD}))

    def test_malformed(self):
        def version(d): d["version"] = 3
        def cover_in_version_1(d): d["graphs"][0]["locations"][5] = {"id": "error", "cover": {"label": "c"}}
        def error_and_cover(d): d.update(version=2); d["graphs"][0]["locations"][5]["cover"] = {"label": "c"}
        def initial(d): d["graphs"][0]["initial"] = "nowhere"
        def target(d): d["graphs"][0]["edges"][0]["to"] = "nowhere"
        def two_operations(d): d["graphs"][0]["edges"][0]["havoc"] = ["y"]
        def no_operation(d): del d["graphs"][0]["edges"][0]["assume"]
        def leaves_error(d): d["graphs"][0]["edges"][0]["from"] = "error"
        def unknown_variable(d): d["graphs"][0]["edges"][1]["assign"]["variable"] = "z"
        def unknown_symbol(d): d["graphs"][0]["edges"][0]["assume"] = "(>= z 0)"
        def wrong_sort(d): d["graphs"][0]["edges"][1]["assign"]["term"] = "true"
        def clash(d): d["declarations"] = ["(declare-const n Int)"]
        def unknown_field(d): d["graphs"][0]["edges"][0]["weight"] = 1
        def unknown_top_field(d): d["comment"] = "x"
        for change in (version, cover_in_version_1, error_and_cover, initial, target, two_operations, no_operation, leaves_error, unknown_variable,
                       unknown_symbol, wrong_sort, clash, unknown_field, unknown_top_field):
            with self.subTest(change.__name__):
                data = copy.deepcopy(load("CountUp"))
                change(data)
                self.assertEqual(check(data), (3, {}))


if __name__ == "__main__":
    unittest.main()
