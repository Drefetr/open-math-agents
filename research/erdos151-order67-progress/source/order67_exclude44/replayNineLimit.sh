#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 -B tightNine.py
g++ -O3 -std=c++17 cuts.cpp -o "$t/cuts"
"$t/cuts" 8624533838211272 >"$t/clauses"
python3 -B nineLimit.py "$t/clauses" |cmp domainNineLimit.csv -
