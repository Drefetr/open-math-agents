#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
sha256sum -c inputs.sha256
for name in path17 path18 inside8 patterns; do
    g++ -std=c++17 -O3 "$name.cpp" -o "$d/$name"
done
"$d/path17"
"$d/path18"
"$d/inside8"
"$d/patterns" "$d/all" "$d/bins"
cmp "$d/bins" tenPrecolour.txt
python3 -B inventory.py "$d/bins" ten44.csv "$d/survivors"
cmp "$d/survivors" tenPrecolour.csv
python3 -B match.py "$d/all" "$d/frontier"
cmp "$d/frontier" frontier.csv
python3 -B crosscheck.py "$d/all"
