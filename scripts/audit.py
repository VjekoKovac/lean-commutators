#!/usr/bin/env python3
"""Check the shape of the targets and of a saved Lean #print axioms report.

This is a supplementary source and output check. It cannot replace a kernel.
"""
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
config = json.loads((root / "comparator.json").read_text())
targets = {"Commutators.witness_bound", "Commutators.upper_bound"}
allowed = {"propext", "Classical.choice", "Quot.sound"}
if set(config["theorem_names"]) != targets or set(config["permitted_axioms"]) != allowed:
    sys.exit("Comparator targets or permissions differ from the expected set")
if (config["challenge_module"], config["solution_module"]) != ("Challenge", "Solution"):
    sys.exit("Unexpected module selection")
sources = sorted((root / "Commutators").glob("*.lean")) + [
    root / "Commutators.lean", root / "Solution.lean"
]
tokens = re.compile(r"\b(?:sorry|admit|sorryAx|axiom|axioms|native_decide|ofReduceBool|ofReduceNat|"
                    r"unsafe|implemented_by|extern|run_cmd|run_tac|Challenge)\b")
for path in sources:
    match = tokens.search(path.read_text())
    if match:
        sys.exit(f"Review token {match.group(0)!r} in {path.name}")
print(f"Scanned {len(sources)} project files in the proof for trust-sensitive tokens.")
challenge = (root / "Challenge.lean").read_text()
if len(re.findall(r"(?m)^  sorry$", challenge)) != 2:
    sys.exit("Unexpected number of reference proof holes")
if re.search(r"(?m)^(?:public )?import (?!Mathlib\.)", challenge):
    sys.exit("Unexpected reference import")
print("Challenge imports only Mathlib and has two reference proof holes.")
requested = set(re.findall(r"(?m)^#print axioms (\S+)$", (root / "Axioms.lean").read_text()))
log = Path(sys.argv[1]) if len(sys.argv) > 1 else root / "verification" / "axioms.txt"
records = re.findall(r"(?m)^'([^']+)' depends on axioms: \[(.*)\]$", log.read_text())
observed = {name for name, _ in records}
if observed != requested or not targets <= requested or len(records) != len(requested):
    sys.exit("Report does not cover every requested declaration exactly once")
for name, fields in records:
    extra = {entry.strip() for entry in fields.split(",") if entry.strip()} - allowed
    if extra:
        sys.exit(f"{name} has unexpected axioms {extra}")
print(f"Checked {len(records)} reported dependencies, including both Comparator targets.")
print("No axiom outside propext, Classical.choice and Quot.sound appeared.")
