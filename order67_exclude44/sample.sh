#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B sample.py >"$tmp/table"
g++ -O3 -std=c++17 sample.cpp -o "$tmp/test"
for i in 0 37 7919 120011;do
 printf "%s " "$i"
 "${GENG:-geng}" -qkD9 13 35:43 "$i/1048576" | "$tmp/test" "$tmp/table"
done
