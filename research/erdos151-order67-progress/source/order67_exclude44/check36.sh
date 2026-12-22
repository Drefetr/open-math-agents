#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(realpath "$1")
g++ -O3 -std=c++17 -march=native -DFAMILY38 -DFAMILY36 -DFINISH37 -DSUPPORT36 cross.cpp -o "$t/end"
"$t/end" "$t/dtable" "$t/table" 100000 0 "$t/ow" "$t/6/inc9" <"$t/6/last" >"$t/6/final"
wc -l "$t/6/final"
