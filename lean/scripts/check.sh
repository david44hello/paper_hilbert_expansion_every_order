#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# Version 1.00. Verify the source manifest, proof library, dependencies and the theorem comparisons.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
(cd .. && sha256sum --quiet -c lean/FROZEN_STATEMENTS_SHA256SUMS)
python3 -B scripts/audit.py --scan
if [[ ${1:-} == --test ]]; then exit 0; fi
if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    if [[ -L .lake/packages || -L .lake/packages/mathlib ]]; then
        echo 'The linked dependency tree is missing Mathlib.olean.' >&2
        exit 1
    fi
    lake exe cache get
fi
lake --no-cache build
lake --no-cache env lean PrintAxioms.lean | python3 -B scripts/audit.py --axioms
lake --no-cache comparator
echo 'PASS: the proofs match their Lean statements.'
