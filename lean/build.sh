#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lake env bash -s -- "$work" <<'BUILD' | tee "$work/axioms.log"
set -euo pipefail
export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
lean -j1 -DwarningAsError=true -o "$1/HarmonicRates.olean" HarmonicRates.lean
lean -j1 -DwarningAsError=true Probe.lean
BUILD
python3 -IB - "$work/axioms.log" <<'PY'
from pathlib import Path
import re
import sys
want = re.findall(r"^#print axioms (\S+)$", Path("Probe.lean").read_text(), re.M)
raw = Path(sys.argv[1]).read_text()
reports = re.findall(r"^'(.*?)' depends on axioms: \[([^\]]*)\]$", raw, re.M)
if len(set(want)) != 13 or want[-1] != "HarmonicRates.counterexample" or [k for k, _ in reports] != want:
    raise SystemExit("Incomplete axiom report")
for name, axioms in reports:
    if set(a.strip() for a in axioms.split(",")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit("Unexpected axiom in " + name)
if raw != Path("build.log").read_text():
    raise SystemExit("Axiom report differs from the recorded output")
print("PASS: 13 declarations with standard axioms only")
PY
