#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export t=$(realpath "$1") LC_ALL=C
for p in dense denseCanon orient36; do
 g++ -O3 -std=c++17 -march=native "$p.cpp" -o "$t/$p"
done
python3 -B denseLinks.py 36 |awk '$1==6' >"$t/bases"
test "$(wc -l <"$t/bases")" = 38
split -l 1 "$t/bases" "$t/b"
printf '%s\n' "$t"/b?? |xargs -P "${JOBS:-8}" -n1 bash -ec 'set -o pipefail; "$t/dense" 35 <"$0" 2>"$0.log" | "$t/denseCanon" >"$0.rep"'
awk '$1==35{a+=$2;b+=$3;c+=$4}END{print a,b,c}' "$t"/b??.log
sort -u "$t"/b??.rep >"$t/all"
"$t/orient36" 3 5000 <"$t/all" >"$t/scr"
wc -l "$t/all" "$t/scr"
