#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export t=$(realpath "$1")
export LC_ALL=C k=$2
g++ -std=c++17 -O3 -march=native -DFAMILY38 -DFAMILY36 -DFINISH37 -DTRIPLE36="$k" cross.cpp -o "$t/x$k"
split -n l/32 "$t/caps$k" "$t/part$k"
printf '%s\n' "$t"/part"$k"??|xargs -P "${JOBS:-8}" -n1 bash -ec '"$t/x$k" "$t/dtable" "$t/table" 100000 0 "$t/ow" <"$0" >"$0.pass" 2>"$0.stats"'
cat "$t"/part"$k"??.pass >"$t/pass$k"
awk '{a+=$1;b+=$2}END{print NR,a,b}' "$t"/part"$k"??.stats
