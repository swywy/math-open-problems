#!/usr/bin/env bash
# The working directory for comparison outputs is fresh on every run.
set -euo pipefail
cd "$(dirname "$0")/.."
work="$(mktemp -d "$PWD/.experiments.XXXXXXXX")"
python3 checks/direct.py > "$work/direct.log"
diff -u evidence/direct.log "$work/direct.log"
g++ -O3 -std=c++17 -Wall -Wextra -Werror -pedantic checks/independent.cpp -o "$work/independent"
"$work/independent" 16 14 > "$work/independent.csv" 2> "$work/independent.log"
diff -u evidence/independent.csv "$work/independent.csv"
diff -u evidence/independent.log "$work/independent.log"
python3 checks/series.py "$work/independent.csv" > "$work/series.log"
diff -u evidence/series.log "$work/series.log"
head -6 "$work/series.log"
echo "All independent computations reproduced the included logs."
