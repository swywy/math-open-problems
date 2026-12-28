#!/usr/bin/env bash
# Run via lake env bash tools/reproduce.sh, or in an equivalent LEAN_PATH.
# Writes only to build/, plus the .olean files compiled beside project sources.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/verification
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
log=build/verification
{ time bash tools/check-growth.sh; } 2>&1 | tee "$log/growth-build.log"
sed -n '/^\[replay\]/,$p' "$log/growth-build.log" > "$log/growth-replay.log"
{ lean --version; lean -s 131072 tools/Targets.lean; } 2>&1 | tee "$log/growth-axioms.log"
lean -s 131072 tools/Match.lean 2>&1 | tee "$log/match.log"
{ time bash tools/check-nanoda-growth.sh; } 2>&1 | tee "$log/growth-nanoda.log"
python3 tools/audit_export.py build/growth.ndjson 2>&1 | tee "$log/growth-export.log"
