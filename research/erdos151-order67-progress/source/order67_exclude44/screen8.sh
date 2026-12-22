#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export tmp=$(realpath "$1")
export LC_ALL=C
g++ -std=c++17 -O3 -march=native orient36.cpp -o "$tmp/orient"
split -n l/64 "$tmp/all" "$tmp/set"
printf '%s\n' "$tmp"/set?? | xargs -P "${JOBS:-8}" -n1 bash -ec '"$tmp/orient" 3 5000 <"$0" >"$0.scr"'
cat "$tmp"/set??.scr >"$tmp/scr"
wc -l "$tmp/scr"
