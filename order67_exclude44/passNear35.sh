#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C t=$(realpath "$1")
flags=(-std=c++17 -march=native -O3 -DNEAR35)
for p in pack36 checkPack36;do
 g++ "${flags[@]}" "$p.cpp" -o "$t/$p"
done
split -n l/24 "$t/scr" "$t/j"
printf '%s\n' "$t"/j?? |xargs -P "${JOBS:-8}" -n1 bash -ec '"$t/pack36" "$0.wit" <"$0" >"$0.pass" 2>"$0.log"; "$t/checkPack36" "$0.wit" <"$0" >"$0.checked"; cmp "$0.pass" "$0.checked"'
awk '{a+=$1;b+=$2;c+=$3;d+=$4}END{print NR,a,b,c,d}' "$t"/j??.log
cat "$t"/j??.pass >"$t/packed"
wc -l "$t/packed"
