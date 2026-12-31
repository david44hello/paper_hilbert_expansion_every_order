#!/usr/bin/env python3
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Version 1.00. Match the declared targets to the map, statement file and printed axioms.
import csv
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parent.parent
FOUNDATIONS = {"propext", "Quot.sound", "Classical.choice"}


def require(ok, reason):
    if not ok:
        raise SystemExit(reason)


def targets():
    config = json.loads((ROOT / "comparator.json").read_text())
    names = config["theorem_names"]
    require(names and len(set(names)) == len(names), "Expected distinct targets")
    require(set(config["permitted_axioms"]) == FOUNDATIONS, "Unexpected axiom policy")
    return names


def scan(names):
    with (ROOT / "CLAIM_MAP.tsv").open() as source:
        rows = csv.DictReader(source, delimiter="\t")
        mapped = [row["lean_declaration"] for row in rows if row["comparator"] == "yes"]
    require(mapped == names, "The compared declarations differ from the claim map")
    proof = (ROOT / "PrintAxioms.lean").read_text()
    require(re.findall(r"^#print axioms (\S+)", proof, re.M) == names, "Probe mismatch")
    files = sorted((ROOT / "HilbertExpansion").rglob("*.lean")) + sorted((ROOT / "GasFollowsEuler").rglob("*.lean")) + sorted((ROOT / "BoltzmannRelaxation").rglob("*.lean")) + sorted((ROOT / "RegistryChallenge").glob("*.lean")) + sorted(ROOT.glob("*.lean"))
    challenge = ROOT / "RegistryChallenge.lean"
    require(challenge.is_file(), "Missing statement file")
    for path in files:
        source = path.read_text()
        require(not re.search(r"(?m)^\s*(?:private\s+)?axiom\b|\bnative_decide\b", source), str(path))
        count = len(re.findall(r"\bsorry\b", source))
        require(count == (len(names) if path == challenge else 0), f"Unexpected placeholders in {path}")
        require(not re.search(r"(?m)^\s*admit\b", source), str(path))
    print("Source and target checks passed.")


def inspect(report, names):
    blocks = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report)
    require([name for name, _ in blocks] == names, "Missing, duplicate or unexpected axiom report")
    for name, items in blocks:
        require({item.strip() for item in items.split(",")} <= FOUNDATIONS, f"Unexpected axiom in {name}")


def main():
    names = targets()
    if sys.argv[1:] in (["--scan"], ["--test"]):
        scan(names)
    elif sys.argv[1:] == ["--axioms"]:
        report = sys.stdin.read()
        print(report, end="")
        inspect(report, names)
    else:
        raise SystemExit("Use --scan, --test or --axioms")


if __name__ == "__main__":
    main()
