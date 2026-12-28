#!/usr/bin/env bash
# Generate a new proof export without modifying the distributed reference file.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
exporter="${LEAN4EXPORT:-lean4export}"
target="${1:-$root/regen.ndjson.gz}"
if [[ -e "$target" ]]; then echo "Output exists, choose a new path" >&2; exit 2; fi
(cd "$root/formal" && lake env "$exporter" Literal -- Xu.sum_existence Literal.question) | gzip -n -9 > "$target"
python3 "$root/checks/audit_export.py" "$target"
