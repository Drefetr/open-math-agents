#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
t=$(realpath "$1")
export t LC_ALL=C
split -n l/8 "$t/strong" "$t/part"
g++ -O3 -std=c++17 -march=native -DFAMILY38 -DFAMILY36 -DNINEONLY -DFINISH37 -DSUPPORT36 cross.cpp -o "$t/support"
printf '%s\n' "$t"/part?? | xargs -P "${JOBS:-8}" -n1 bash -ec '
 python3 -B incidence.py <"$0" >"$0.inc"
 "$t/support" "$t/dtable" "$t/table" 100000 0 "$t/ow" "$0.inc" <"$0" >"$0.res" 2>"$0.log"'
cat "$t"/part??.res >"$t/res"
cat "$t"/part??.inc >"$t/inc"
awk '{a+=$1;b+=$2}END{print NR,a,b}' "$t"/part??.log
