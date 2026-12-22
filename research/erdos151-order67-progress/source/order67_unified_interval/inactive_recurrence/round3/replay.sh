#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONDONTWRITEBYTECODE=1
python3 ../../hall/ReplayFrontier.py
for name in Restore67 Bare7 RestoreExtra Recurrence; do
    g++ -O3 -std=c++17 -Wall -Wextra "$name.cpp" -o "$tmp/$name"
    "$tmp/$name" > "$tmp/$name.out"
    if [[ "$name" != Recurrence ]]; then
        diff -u "$name.txt" "$tmp/$name.out"
    fi
done
python3 Restore8.py | diff -u Restore8.txt -
python3 Independent.py
python3 TopExchange.py | diff -u TopExchange.csv -
python3 PureSlack.py
python3 Pure42.py
python3 Mixed42.py
python3 Triple42.py
python3 Fibre42.py "$tmp/all.csv" "$@"
python3 Residual.py "$tmp/all.csv" "$tmp/Recurrence.out" "$tmp/left.csv" > "$tmp/Counts.csv"
diff -u Counts.csv "$tmp/Counts.csv"
gzip -dc Residual.csv.gz | cmp - "$tmp/left.csv"
cat Counts.csv
