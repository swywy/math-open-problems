#!/usr/bin/env bash
# Lean 4.24.0 with bundled Std. No mathlib, Lake project or additional tactics.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p ../build/lean ../logs
export LEAN_PATH="$PWD/../build/lean"
lean --version
if [ "$(lean --short-version)" != "4.24.0" ]; then
    echo "This transcript uses Lean 4.24.0." >&2; exit 2
fi
base=(-j1 -s 128000 -DwarningAsError=true)
for m in Ternary Geometry Moves Stripes Packed Invariant Stream Rules Checkpoints Hints Small Eleven Consequences Combined; do
    echo "$m.lean"
    lean "${base[@]}" -o "$LEAN_PATH/$m.olean" "$m.lean"
done
echo "Replaying in a fresh Std environment without Hints"
lean "${base[@]}" --run Replay.lean
