#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
flock /tmp/math-sprint-lean-build.lock bash -euo pipefail -c '
  lean --version
  if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Tactic/Ring.olean ]]; then
    lake exe cache get Mathlib.Algebra.Order.Archimedean.Real.Basic Mathlib.Tactic.Ring \
      Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith \
      Mathlib.Tactic.LinearCombination Mathlib.Tactic.GCongr Mathlib.Tactic.NormNum
  fi
  echo "Mathlib revision $(git -C .lake/packages/mathlib rev-parse HEAD)"
  sha256sum HarmonicRates.lean
  echo "lake build HarmonicRates"
  lake build HarmonicRates
' 2>&1 | sed -E 's@/(home|Users)/[^/[:space:]]+@~@g' | tee build.log
if grep -Eiq 'sorry|error:|warning:|admit|ofReduceBool|ofReduceNat' build.log; then
  echo 'Unexpected diagnostic or axiom.' >&2
  exit 1
fi
grep -Fq "HarmonicRates.counterexample' depends on axioms" build.log
