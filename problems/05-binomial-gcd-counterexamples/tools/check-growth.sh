#!/usr/bin/env bash
# Run at the project root via lake env bash tools/check-growth.sh
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean --version
for part in Chung/Base Chung/Forms Chung/Band Growth/Primes Growth/Energy Growth/Ratio Growth/Doubling Growth/Cosets Growth/PowerCosets Growth/Blocks Growth/Assign Growth/Arrange Growth/Sparse Growth/Carries
do
  echo "[compile] $part.lean"
  lean -s 131072 -o "$part.olean" "$part.lean"
done
echo "[lemmas]"
lean tools/Structure.lean
echo "[compile] Growth/Transfer.lean"
lean -s 131072 -o Growth/Transfer.olean Growth/Transfer.lean
echo "[compile] Growth/Width.lean"
lean -s 131072 -o Growth/Width.olean Growth/Width.lean
echo "[compile] Growth.lean"
lean -s 131072 -o Growth.olean Growth.lean
echo "[statement check]"
lean -s 131072 tools/Match.lean
echo "[replay]"
lean -s 131072 --run tools/ReplayGrowth.lean
