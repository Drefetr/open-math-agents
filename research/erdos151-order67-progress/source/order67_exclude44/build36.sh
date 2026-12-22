#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(realpath "$1")
for name in orient36 denseWeights cross;do
  g++ -O3 -std=c++17 -march=native -DFAMILY38 -DFAMILY36 -DFINISH37 "$name.cpp" -o "$tmp/$name"
done
python3 -B denseTable.py "$tmp/dtable.top" 36 >"$tmp/dtable"
python3 -B transferTable.py >"$tmp/table"
python3 -B ownerInc.py >"$tmp/ow"
