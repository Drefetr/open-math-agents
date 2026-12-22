#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export tmp=$(realpath "$1")
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
for name in dense denseCanon;do g++ -std=c++17 -O3 -march=native "$name.cpp" -o "$tmp/$name";done
python3 -B denseLinks.py 38 >"$tmp/bases"
awk '{print >("'"$tmp"'/in"NR)}' "$tmp/bases"
seq 1 "$(wc -l < "$tmp/bases")" | xargs -P "${JOBS:-7}" -n1 bash -ec 'set -o pipefail; "$tmp/dense" 38 <"$tmp/in$0" 2>"$tmp/log$0" |"$tmp/denseCanon" >"$tmp/rep$0"'
awk '$1==38{a+=$2;b+=$3;c+=$4}END{print a,b,c}' "$tmp"/log[0-9]*
sort -u "$tmp"/rep[0-9]* >"$tmp/all"
wc -l "$tmp/bases" "$tmp/all"
