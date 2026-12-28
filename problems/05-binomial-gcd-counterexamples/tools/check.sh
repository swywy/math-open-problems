#!/usr/bin/env bash
# Run inside the extracted project, after the mathlib environment is prepared.
# Standard use: lake env bash tools/check.sh
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
python3 tools/verify.py
for part in Chung/Base Chung/Forms Chung/Carries Chung/Cover Chung/Data Chung/Kernel Chung/Band Chung
do
  echo "[compile] $part.lean"
  lean -s 131072 -o "$part.olean" "$part.lean"
done
echo "[replay]"
lean -s 131072 --run tools/Replay.lean
