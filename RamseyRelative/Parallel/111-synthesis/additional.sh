#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export LC_ALL=C PYTHONHASHSEED=0
par=$(realpath "$1")
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B domains.py
python3 -B edge_floors.py
python3 -B check.py "$par"
python3 -B width.py "$par"
g++ -std=c++17 -O3 -Wall -Wextra -Werror merges.cpp -o "$tmp/merge"
"$tmp/merge" >"$tmp/orders"
python3 -B crosscheck.py "$par" "$tmp/orders"
echo "PASS additional checks"
