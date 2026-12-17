#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export tmp=$(realpath "$1")
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
for name in orient37 denseWeights cross;do
  g++ -O3 -std=c++17 -march=native -DFAMILY38 -DFAMILY37 "$name.cpp" -o "$tmp/$name"
done
split -n l/64 "$tmp/all" "$tmp/start"
printf '%s\n' "$tmp"/start?? | xargs -P "${JOBS:-8}" -n1 bash -ec '
 "$tmp/orient37" <"$0" >"$0.scr"
 "$tmp/denseWeights" "$tmp/dtable" <"$0.scr" >"$0.caps" 2>"$0.stats"
 "$tmp/cross" "$tmp/dtable" "$tmp/table" 4000 0 <"$0.caps" >"$0.pass" 2>"$0.log"'
for x in scr caps pass;do cat "$tmp"/start??."$x" >"$tmp/$x";done
awk '{a+=$2;b+=$3;c+=$4;d+=$5}END{print NR,a,b,c,d}' "$tmp"/start??.stats
awk '{a+=$1;b+=$2}END{print NR,a,b}' "$tmp"/start??.log
