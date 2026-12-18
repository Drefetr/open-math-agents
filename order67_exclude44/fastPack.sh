#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C t=$(realpath "$1")
flags=(-std=c++17 -march=native -O3 -DFASTPACK -DRESIDUAL_EDGES="$2" -DROW_GOAL="$3")
for p in pack36 checkPack36;do
 g++ "${flags[@]}" "$p.cpp" -o "$t/fast$p"
done
jobs=72
if [[ $(wc -l <"$t/fast") -lt 144 ]];then jobs=1;fi
split -n l/"$jobs" "$t/fast" "$t/u"
printf '%s\n' "$t"/u?? | xargs -P "${JOBS:-7}" -n1 bash -ec '
 "$t/fastpack36" "$0.wit" <"$0" >"$0.pass" 2>"$0.log"
 "$t/fastcheckPack36" "$0.wit" <"$0" >"$0.checked"
 cmp "$0.pass" "$0.checked"'
awk -v jobs="$jobs" '{a+=$1;b+=$2;c+=$3;d+=$4}END{print NR,a,b,c,d;if(NR!=jobs)exit 1}' "$t"/u??.log
cat "$t"/u??.pass > "$t/packed"
wc -l "$t/packed"
