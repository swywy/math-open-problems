#!/usr/bin/env bash
# Run from any folder. Uses the Lean version in formal/lean-toolchain.
set -euo pipefail
cd "$(dirname "$0")/../formal"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
lean --version
lake --version
lake build Xu Literal
lake env lean -DwarningAsError=true Audit.lean
python3 ../checks/all_axioms.py
lake env leanchecker -v Xu Literal
echo "PASS: replay from imports"
if [[ "${1:-}" != --modules-only ]]; then
  lake env leanchecker --fresh -v Literal
  echo "PASS: fresh replay of Literal including its imports"
fi
