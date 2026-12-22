#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 ../../hall/ReplayFrontier.py
python3 ../five/Weight.py
python3 FixedSix.py
for stem in Contact PureResidual; do
    g++ -O3 -std=c++17 "$stem.cpp" -o "$tmp/$stem"
    "$tmp/$stem" > "$tmp/$stem.csv"
    cmp "$tmp/$stem.csv" "$stem.csv"
    python3 "Check$stem.py"
done
for stem in Incidence RootMasks Frontier; do
    python3 "$stem.py" "$tmp/$stem.csv"
    cmp "$tmp/$stem.csv" "$stem.csv"
done
python3 CheckMasks.py
if [[ ${1:-} == --lean ]]; then
    lean Contact.lean
fi
