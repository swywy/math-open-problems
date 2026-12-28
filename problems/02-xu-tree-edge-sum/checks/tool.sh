#!/usr/bin/env bash
# Build either extra checker tool from a pinned commit, in a new subdirectory.
# Run as "bash checks/tool.sh nanoda" or "bash checks/tool.sh lean4export".
set -euo pipefail
cd "$(dirname "$0")/.."
case "${1:-}" in
  nanoda)
    url=https://github.com/ammkrn/nanoda_lib.git
    rev=7aa17cf6d5aca6a298db935f5a317076db2d1e25
    ;;
  lean4export)
    url=https://github.com/leanprover/lean4export.git
    rev=d065b0009aed0520e9e99752847a33b337661690
    ;;
  *) echo "usage: bash checks/tool.sh nanoda|lean4export" >&2; exit 2 ;;
esac
dest="$PWD/.tools/$1"
if [[ ! -e "$dest" ]]; then
  mkdir -p "$dest"
  git -C "$dest" init -q
  git -C "$dest" fetch --depth=1 "$url" "$rev"
  git -C "$dest" checkout -q --detach FETCH_HEAD
fi
cd "$dest"
[[ "$(git rev-parse HEAD)" == "$rev" ]] || { echo "Unexpected revision" >&2; exit 2; }
git diff --quiet HEAD --
case "$1" in
  nanoda)
    cargo build --locked --release
    echo "NANODA=$dest/target/release/nanoda_bin"
    ;;
  lean4export)
    lake build lean4export
    echo "LEAN4EXPORT=$dest/.lake/build/bin/lean4export"
    ;;
esac
