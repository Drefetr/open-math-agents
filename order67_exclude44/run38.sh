#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export tmp=$(realpath "$1")
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
flags=(-O3 -std=c++17 -march=native -DFAMILY38)
tag=""
prefix=shard
if [[ ${2:-} == broad ]];then flags+=(-DLOCAL38);tag=B;prefix=broad;fi
g++ "${flags[@]}" denseWeights.cpp -o "$tmp/w$tag"
g++ "${flags[@]}" cross.cpp -o "$tmp/x$tag"
"$tmp/w$tag" "$tmp/dtable" <"$tmp/all" >"$tmp/caps$tag"
split -n l/32 "$tmp/caps$tag" "$tmp/$prefix"
export tag
printf '%s\n' "$tmp"/"$prefix"?? | xargs -P "${JOBS:-7}" -n1 bash -ec '"$tmp/x$tag" "$tmp/dtable" "$tmp/table" 4000 0 <"$0" >"$0".pass 2>"$0".log'
cat "$tmp"/"$prefix"??.pass >"$tmp/pass$tag"
awk '{s+=$1;t+=$2}END{print NR,s,t}' "$tmp"/"$prefix"??.log
wc -l "$tmp/pass$tag"
if [[ -z $tag ]];then test ! -s "$tmp/pass";fi
