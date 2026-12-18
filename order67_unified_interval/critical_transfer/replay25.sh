#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
sha256sum -c inputs.sha256
for prog in patterns Cascade Audit25; do
    g++ -std=c++17 -O3 -Wall -Wextra "$prog.cpp" -o "$d/$prog"
done
"$d/patterns" "$d/all" "$d/bins"
cmp "$d/bins" tenPrecolour.txt
echo "cd822459b7ad52681a5c6a714543ac161ad2f6717d2d36f891b1fb90e9a734c6  $d/all" | sha256sum -c -
for prog in Cascade Audit25; do
    "$d/$prog" "$d/all" | tee "$d/$prog.txt"
    cmp "$d/$prog.txt" Cascade.txt
done
echo "Both support checks empty. No embedded order-24 witness."
