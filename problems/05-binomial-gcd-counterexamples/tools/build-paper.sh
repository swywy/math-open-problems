#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/paper
cp report/Unbounded.tex build/paper/
cd build/paper
export TZ=UTC
export SOURCE_DATE_EPOCH=1798416000
export FORCE_SOURCE_DATE=1
for pass in 1 2; do
  pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode Unbounded.tex >"pass-$pass.log" || {
    tail -30 "pass-$pass.log"
    exit 1
  }
done
grep 'Output written' pass-2.log
if grep -E 'Overfull|Underfull|Warning:|undefined references' pass-2.log; then
  echo 'Inspect the typesetting diagnostics above.' >&2
fi
sha256sum Unbounded.pdf
