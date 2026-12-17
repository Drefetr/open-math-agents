#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
export tmp
trap 'rm -rf "$tmp"' EXIT
for name in clauses12 denseCanon sparse; do
 g++ -O3 -march=native -std=c++17 "$name.cpp" -o "$tmp/$name"
done
if [[ ${1:-} != --exceptions ]]; then
 for e in 26 27;do
   export e
   seq 0 63|xargs -P "${JOBS:-7}" -n1 bash -ec '"$tmp/sparse" "$e" "$0" 64 >"$tmp/o$e-$0" 2>"$tmp/l$e-$0"'
   awk 'NR==1{n=$2} $2!=n{exit 1} {s+=$3;f+=$4}END{print $1,n,s,f;if(NR!=64)exit 1}' "$tmp/l$e-"*
 done |diff -u sparse27.txt -
 test "$(cat "$tmp"/o26-* |wc -l)" = 0
 awk '{print 27,$0}' "$tmp"/o27-*|"$tmp/denseCanon"|sort |cmp exceptions27.txt -
fi
"$tmp/clauses12" <exceptions27.txt >"$tmp/clauses"
python3 -B forced12.py exceptions27.txt "$tmp/clauses" |diff -u dispositions27.txt -
