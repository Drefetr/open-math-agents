#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(realpath "$1")
for name in denseWeights cross; do
 g++ -O3 -std=c++17 -march=native -DFAMILY38 -DFAMILY36 -DMAX8 -DFINISH37 "$name.cpp" -o "$t/$name"
done
"$t/denseWeights" "$t/dtable" <"$t/last" >"$t/caps"
"$t/cross" "$t/dtable" "$t/table" 100000 0 "$t/ow" <"$t/caps" >"$t/strong"
wc -l "$t/strong"
