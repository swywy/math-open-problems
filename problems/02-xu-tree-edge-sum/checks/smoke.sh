#!/usr/bin/env bash
# Quick offline test with Python 3.9+, gzip and standard shell utilities.
# It checks examples, program output and the inventory of the proof export.
# Actual proof checking is in lean.sh or external.sh.
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python3 checks/illustrations.py
for name in seven nine thirteen; do
  python3 experiments/construct.py < "examples/$name.json" | cmp - "examples/$name.cert.json"
  python3 experiments/verify.py < "examples/$name.cert.json"
done
python3 experiments/test.py --degrees 15 --modules 6 --random 300
python3 checks/audit_export.py proof/trees.ndjson.gz
python3 checks/consistency.py
echo "PASS: offline smoke test. Use lean.sh or external.sh for proof checking."
