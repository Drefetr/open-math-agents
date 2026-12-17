#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
export tmp
trap 'rm -rf "$tmp"' EXIT
g++ -std=c++17 -O3 -march=native sparse.cpp -o "$tmp/sp"
seq 19 25 | while read -r e; do for i in {0..7};do echo "$e $i";done; done |
 xargs -P "${JOBS:-7}" -n2 bash -ec '"$tmp/sp" "$0" "$1" 8 >"$tmp/o$0-$1" 2>"$tmp/l$0-$1"'
for e in {19..25};do
 awk 'NR==1{n=$2} $2!=n{exit 1} {s+=$3;f+=$4}END{print $1,n,s,f;if(NR!=8||f)exit 1}' "$tmp"/l"$e"-?
done | diff -u sparse.txt -
