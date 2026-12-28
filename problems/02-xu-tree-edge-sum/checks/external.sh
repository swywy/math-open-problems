#!/usr/bin/env bash
# The reference export can be checked without Lean, Lake, or Mathlib.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
proof="${1:-$root/proof/trees.ndjson.gz}"
checker="${NANODA:-nanoda_bin}"
python3 "$root/checks/audit_export.py" "$proof"
gzip -dc "$proof" | "$checker" "$root/checks/nanoda.json"
echo "PASS: independent type check"
ulimit -c 0
python3 "$root/checks/reject.py" "$checker" "$proof"
