#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(realpath "$1")
k=$2
g++ -O3 -std=c++17 -march=native -DFAMILY38 -DFAMILY36 -DFINISH37 -DTRIPLE36="$k" -DMAXS=4 -DSUPPORT36 cross.cpp -o "$t/support$k"
cut -d' ' -f1,2,4- "$t/strong$k" |python3 -B incidence.py >"$t/inc$k"
"$t/support$k" "$t/dtable" "$t/table" 100000 0 "$t/ow" "$t/inc$k" <"$t/strong$k" >"$t/final$k"
