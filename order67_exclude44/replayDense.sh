#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
export tmp
trap 'rm -rf "$tmp"' EXIT
build(){ g++ -std=c++17 -O3 -march=native "$1.cpp" -o "$tmp/$1"; }
shards(){
 split -n l/7 "$tmp/$1" "$tmp/$1.part"
 printf '%s\n' "$tmp"/"$1".part?? | xargs -P "${JOBS:-7}" -n1 bash -ec "$2"' <"$0" >"$0.result" 2>"$0.log"'
 cat "$tmp"/"$1".part??.result >"$tmp/$3"
}
python3 -B endpoint44.py | diff -u endpoint44.txt -
python3 -B denseLinks.py >"$tmp/links"
python3 -B denseTable.py >"$tmp/table"
for name in dense denseCanon denseWeights denseExchange denseFinal denseLast; do build "$name"; done
shards links '"$tmp/dense" 40' raw
awk '$1<=42{n[$1]+=$2;s[$1]+=$3;t[$1]+=$4}END{for(i=40;i<=42;i++)print i,n[i],s[i],t[i]}' "$tmp"/links.part??.log
awk '$1<=42' "$tmp/raw" | "$tmp/denseCanon" >"$tmp/iso"
"$tmp/denseWeights" "$tmp/table" <"$tmp/iso" >"$tmp/caps"
shards caps '"$tmp/denseExchange"' out
cmp denseExchange.txt "$tmp/out"
shards out '"$tmp/denseFinal" "$tmp/table"' joint
cmp denseJoint.txt "$tmp/joint"
python3 -B denseRoot.py <"$tmp/joint" >"$tmp/root"
"$tmp/denseLast" "$tmp/table" "$tmp/root" <"$tmp/joint" >"$tmp/last"
wc -l "$tmp"/{out,joint,last}
cmp denseLast.txt "$tmp/last"
(cd "$tmp"; sha256sum links table raw iso caps out joint root last) | diff -u dense.sha256 -
