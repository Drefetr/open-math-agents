#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../../.."
d=$(mktemp -d)
trap 'rm -rf "$d"' EXIT
export TMPDIR="$d" LC_ALL=C PYTHONDONTWRITEBYTECODE=1
(
    cd critical_transfer/round4
    g++ -std=c++17 -O3 Links.cpp -o "$d/links"
    python3 -B ../round3/Seeds.py "$d/seeds"
    echo "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a  $d/seeds" | sha256sum -c -
    "$d/links" "$d/seeds" "$d/small" "$d/raw"
    python3 -B Floor.py "$d/small" | diff -u Floor.csv -
    echo "Checked witness floor"
)
cd hall/edge110/round4/three_bare
for f in PureSix Seven Eight; do
    g++ -O3 -std=c++17 "$f.cpp" -o "$d/$f"
    "$d/$f" >"$d/$f.txt"
    diff -u "$f.txt" "$d/$f.txt"
    echo "Checked $f"
done
