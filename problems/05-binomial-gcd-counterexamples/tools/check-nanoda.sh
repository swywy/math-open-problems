#!/usr/bin/env bash
# Run after tools/check.sh. Point the two variables at the pinned binaries.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
exporter=${LEAN4EXPORT:-lean4export}
checker=${NANODA:-nanoda_bin}
mkdir -p build
"$exporter" Chung -- Chung.interior Chung.family_counterexample Chung.family_not_special Chung.infinitely_many Chung.refute_bound > build/chung.ndjson
wc -cl build/chung.ndjson
sha256sum build/chung.ndjson
"$checker" tools/nanoda.json < build/chung.ndjson
