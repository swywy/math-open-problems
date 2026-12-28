#!/usr/bin/env bash
# Run after tools/check-growth.sh. Point the two variables at the pinned binaries.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
exporter=${LEAN4EXPORT:-lean4export}
checker=${NANODA:-nanoda_bin}
mkdir -p build
"$exporter" Growth -- Growth.unbounded Growth.infinitely_many Growth.unbounded_excess Growth.original > build/growth.ndjson
wc -cl build/growth.ndjson
sha256sum build/growth.ndjson
"$checker" tools/nanoda-growth.json < build/growth.ndjson
