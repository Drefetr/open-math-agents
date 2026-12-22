#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(realpath "$1")
export t LC_ALL=C
for name in denseWeights cross; do
 g++ -O3 -std=c++17 -march=native -DFAMILY38 -DFAMILY36 -DNINEONLY -DFINISH37 "$name.cpp" -o "$t/$name"
done
"$t/denseWeights" "$t/dtable" <"$t/last" >"$t/caps"
split -n l/16 "$t/caps" "$t/shard"
printf '%s\n' "$t"/shard?? | xargs -P "${JOBS:-8}" -n1 bash -ec '"$t/cross" "$t/dtable" "$t/table" 100000 0 "$t/ow" <"$0" >"$0.strong" 2>"$0.cl"'
cat "$t"/shard??.strong >"$t/strong"
awk '{a+=$1;b+=$2}END{print NR,a,b}' "$t"/shard??.cl
