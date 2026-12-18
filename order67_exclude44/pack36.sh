#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export t=$(realpath "$1")
export LC_ALL=C
g++ -O3 -march=native -std=c++17 pack36.cpp -o "$t/pack"
g++ -O3 -march=native -std=c++17 checkPack36.cpp -o "$t/check"
split -n l/96 "$t/marks" "$t/g"
printf '%s\n' "$t"/g?? | xargs -P "${JOBS:-8}" -n1 bash -ec '"$t/pack" "$0.wit" <"$0" >"$0.pass" 2>"$0.log"; "$t/check" "$0.wit" <"$0" >"$0.checked"; cmp "$0.pass" "$0.checked"'
cat "$t"/g??.pass >"$t/packed"
awk '{a+=$1;b+=$2;c+=$3;d+=$4}END{print NR,a,b,c,d}' "$t"/g??.log
