#!/usr/bin/env bash
# Run inside a Lean 4.24.0 environment with Mathlib v4.24.0 on LEAN_PATH.
# In a normal project checkout use: lake env bash check.sh
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d "$PWD/.rebuild.XXXXXXXX")"
mkdir -p "$out/Staircase"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
for x in Arithmetic Geometry Assembly Coordinates Vertices Classification Stability Counting Deletions BlockCount Result; do
  echo "checking Staircase/$x.lean"
  lean -DwarningAsError=true -o "$out/Staircase/$x.olean" "Staircase/$x.lean"
done
lean -DwarningAsError=true -o "$out/Staircase.olean" Staircase.lean
lean -DwarningAsError=true Audit.lean
lean -DwarningAsError=true Specification.lean
lean -DwarningAsError=true --run Replay.lean
if [ -n "${LEAN4EXPORT:-}" ]; then
  "$LEAN4EXPORT" Staircase -- Staircase.conjecture_6_1 > "$out/theorem.ndjson"
  gzip -dc evidence/theorem.ndjson.gz | cmp - "$out/theorem.ndjson"
  echo 'Lean export matches the supplied proof byte for byte.'
fi
echo 'All Lean checks passed.'
