#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export t=$(realpath "$1")
export LC_ALL=C k=$2
for name in denseWeights cross;do
  g++ -std=c++17 -O3 -march=native -DFAMILY38 -DFAMILY36 -DFINISH37 -DTRIPLE36="$k" -DMAXS="$3" "$name.cpp" -o "$t/${name}$k"
done
"$t/denseWeights$k" "$t/dtable" <"$t/marks" >"$t/low$k"
split -n l/48 "$t/low$k" "$t/s$k"
printf '%s\n' "$t"/s"$k"??|xargs -P "${JOBS:-8}" -n1 bash -ec '"$t/cross$k" "$t/dtable" "$t/table" 4000 0 <"$0" >"$0.pre" 2>"$0.stats"'
cat "$t"/s"$k"??.pre >"$t/pre$k"
awk '{a+=$1;b+=$2}END{print NR,a,b}' "$t"/s"$k"??.stats
