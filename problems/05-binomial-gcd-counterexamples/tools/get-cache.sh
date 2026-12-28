#!/usr/bin/env bash
# Run after MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
set -euo pipefail
cd "$(dirname "$0")/.."
mapfile -t modules < <(awk '/^import Mathlib\./ {print $2}' Chung/*.lean Growth/*.lean Chung.lean Growth.lean | LC_ALL=C sort -u)
test "${#modules[@]}" -gt 0
lake exe cache get "${modules[@]}"
