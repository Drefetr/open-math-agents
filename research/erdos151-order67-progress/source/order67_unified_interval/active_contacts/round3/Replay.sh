#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 ../../hall/ReplayFrontier.py
closure=../../inactive_recurrence/closure43
compile() {
    g++ -O3 -std=c++17 "$1.cpp" -o "$tmp/${1##*/}"
}
if [[ ${1:-} == --imports ]]; then
    shift
    compile ../../pure_neighbourhoods/five/Caps
    "$tmp/Caps"
    for check in EightThree RestoreOne; do
        compile "$closure/$check"
        "$tmp/$check" > "$tmp/$check.txt"
        diff -u "$closure/$check.txt" "$tmp/$check.txt"
    done
fi
for check in SixRestore TwoBare RestoreSeven; do
    compile "$check"
    "$tmp/$check"
done
python3 TripleTest.py
compile Weighted
for b in 0 1 2; do
    "$tmp/Weighted" "$b" $((109-2*b)) > "$tmp/g$b"
done
python3 Check.py "$tmp" "$@"
for csv in Prices Frontier Supports; do
    cmp "$csv.csv" "$tmp/$csv.csv"
done
echo 'All three CSVs reproduced.'
