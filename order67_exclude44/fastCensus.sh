#!/usr/bin/env bash
# Write a sorted, deduplicated list to DIR/fast. Use a fresh directory.
set -euo pipefail
cd "$(dirname "$0")"
export t=$(realpath "$1") e=$2 LC_ALL=C
d=$3
export high=${4:-$e}
[[ $d =~ ^[5678]$ ]]
(( e>=28 && high>=e && high<=35 ))
flags=(-O3 -std=c++17 -march=native -DFASTHEADS)
if (( e<=34 ));then flags+=(-DBASE_ORBITS);fi
for p in dense denseCanon;do
 g++ "${flags[@]}" "$p.cpp" -o "$t/$p"
done
if [[ $d == 5 ]];then
 (( high<=30 ))
 python3 -B denseLinks.py 30 > "$t/bases"
elif [[ $d == 7 ]];then
 python3 -B denseLinks.py 35 > "$t/bases"
else
 python3 -B denseLinks.py 36 "$d" > "$t/bases"
fi
case $d in
 5) n=14 ;;
 6) n=38 ;;
 7) n=105 ;;
 8) n=279 ;;
esac
test "$(wc -l <"$t/bases")" = "$n"
split -l 1 "$t/bases" "$t/j"
printf '%s\n' "$t"/j?? | xargs -P "${JOBS:-7}" -n1 bash -ec '
 set -o pipefail
 "$t/dense" "$e" "$high" <"$0" 2>"$0.log" | "$t/denseCanon" >"$0.rep"'
# Empty shards legitimately produce no statistics.
awk -v e="$e" -v h="$high" '$1<e||$1>h {exit 1} {a[$1]+=$2;b[$1]+=$3;c[$1]+=$4} END{for(i=e;i<=h;i++) print i,a[i]+0,b[i]+0,c[i]+0}' "$t"/j??.log
sort -u "$t"/j??.rep >"$t/fast"
wc -l "$t/fast"
