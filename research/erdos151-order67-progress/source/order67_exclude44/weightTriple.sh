#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export t=$(realpath "$1")
export LC_ALL=C k=$2
g++ -std=c++17 -O3 -march=native -DFAMILY38 -DFAMILY36 -DTRIPLE36="$k" denseWeights.cpp -o "$t/w$k"
"$t/w$k" "$t/dtable" <"$t/marks" >"$t/caps$k"
wc -l "$t/caps$k"
