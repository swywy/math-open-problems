#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out="${1:-../output/pdf}"
mkdir -p "$out"
out="$(cd "$out" && pwd)"
work="$(mktemp -d)"
trap 'rm -f "$work"/*.aux "$work"/*.log "$work"/*.out "$work"/*.pdf "$work"/*.toc "$work"/*.stdout "$work"/*.tex; rmdir "$work" || true' EXIT
python3 figures.py "$work"
cp report.tex "$work"/
cd "$work"
export SOURCE_DATE_EPOCH=1798376400
for pass in 1 2 3; do
  xelatex -halt-on-error -file-line-error -interaction=nonstopmode report.tex > "$pass.stdout" || { tail -40 "$pass.stdout"; exit 1; }
done
grep -E "Warning|Overfull|Missing character|Output written" report.log || true
cp report.pdf "$out/xu-tree-sum-zh.pdf"
