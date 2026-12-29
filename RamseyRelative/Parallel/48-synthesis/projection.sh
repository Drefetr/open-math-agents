#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
ulimit -v 1048576
timeout 60s g++ -Wall -Wextra -pedantic -std=c++17 -O3 projection35.cpp -o "$tmp/test"
timeout 120s "$tmp/test" > "$tmp/out"
awk '$1=="row"{print $2}' "$tmp/out" > "$tmp/list"
cmp Eligible.txt "$tmp/list"
grep -v '^row ' "$tmp/out" > "$tmp/summary"
diff -u Projection.txt "$tmp/summary"
timeout 240s python3 -B verify35.py Eligible.txt > "$tmp/second"
diff -u Verify35.txt "$tmp/second"
cat "$tmp/summary" "$tmp/second"
