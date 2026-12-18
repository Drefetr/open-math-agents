#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
for target in Restore RestoreOne EightBare EightThree; do
    g++ -std=c++17 -O3 "$target.cpp" -o "$tmp/$target"
    "$tmp/$target" >"$tmp/$target.txt"
    cmp "$target.txt" "$tmp/$target.txt"
    echo "$target verified"
done
for program in mixed_rank peel tight repay extras top; do
    python3 -B "$program.py"
done
python3 -B top_counts.py "$tmp/top_counts.csv"
if [[ $# != 0 ]]; then
    python3 -B regenerate.py "$1" "$tmp/baseline.csv"
    cmp baseline.csv "$tmp/baseline.csv"
fi
python3 -B tied.py "$tmp/tied.csv"
cmp tied.csv "$tmp/tied.csv"
python3 -B residual.py "$tmp"
python3 -B population.py "$tmp"
for name in top_counts cuts groups population survivors; do
    cmp "$name.csv" "$tmp/$name.csv"
done
python3 -B audit.py
