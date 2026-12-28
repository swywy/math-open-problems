#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build logs
CXX="${CXX:-g++}"
"$CXX" --version >logs/cxx.txt
for i in columns cells; do
  "$CXX" -O3 -Wall -Wextra -std=c++17 "check/$i.cpp" -o "build/$i"
  grep -v '^#' check/targets.txt | "build/$i" > "logs/$i.log"
  grep -E '^[0-9]+ [0-9]+ [0-9]+$' "logs/$i.log" > "build/$i.rows"
  grep -E '^(width=|PASS)' "logs/$i.log"
done
cmp build/columns.rows build/cells.rows
echo "PASS both scanners agree on all $(wc -l < build/columns.rows) rows."
python3 check/formula.py | tee logs/formula.log
