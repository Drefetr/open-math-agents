#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
export tmp=$(realpath "$1")
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
if [[ ${2:-} == --short ]];then
    g++ -O3 -std=c++17 -march=native -DFAMILY38 -DLOCAL38 cross.cpp -o "$tmp/xB"
    cp candidates38.txt "$tmp/passB"
    split -n l/32 "$tmp/passB" "$tmp/recheck"
    for f in "$tmp"/recheck??;do mv "$f" "$tmp/broad${f: -2}.pass";done
else
    bash run38.sh "$tmp" broad
fi
python3 -B ownerInc.py >"$tmp/ow"
printf '%s\n' "$tmp"/broad??.pass | xargs -P "${JOBS:-7}" -n1 bash -ec '"$tmp/xB" "$tmp/dtable" "$tmp/table" 100000 0 "$tmp/ow" <"$0" >"${0%.pass}.strong" 2>"${0%.pass}.sl"'
cat "$tmp"/broad??.strong >"$tmp/final"
awk '{s+=$1;t+=$2}END{print NR,s,t}' "$tmp"/broad??.sl
wc -l "$tmp/final"
cmp candidates38.txt "$tmp/passB"
cmp last38.txt "$tmp/final"
python3 -B incidence.py <"$tmp/final" >"$tmp/inc"
"$tmp/xB" "$tmp/dtable" "$tmp/table" 100000 0 "$tmp/ow" "$tmp/inc" <"$tmp/final" >"$tmp/last"
test ! -s "$tmp/last"
python3 -B domain38.py >"$tmp/domain38.csv"
cmp domain38.csv "$tmp/domain38.csv"
(cd "$tmp"; if [[ ${2:-} == --short ]];then tail -n +2 "$dir/broad38.sha256" | sha256sum -c -;else sha256sum -c "$dir/broad38.sha256";fi)
python3 -B boundary37.py
