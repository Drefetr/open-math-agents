#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
dir=$PWD
t=$(mktemp -d)
export t
trap 'rm -rf "$t"' EXIT
case ${1:-} in
 --short)
   cp leftIndependentNine.txt "$t/out"
   (cd "$t";tail -1 "$dir/independentNine.sha256" | sha256sum -c -)
   python3 -B independentNine.py --check <"$t/out"
   exit ;;
 --census)
   shift
   dirs=("$@") ;;
 '')
   dirs=()
   for d in 5 6 7;do
      mkdir "$t/$d"
      if [[ $d == 5 ]];then high=30;else high=34;fi
      bash fastCensus.sh "$t/$d" 28 "$d" "$high"
      dirs+=("$t/$d")
   done ;;
 *) exit 2 ;;
esac
{
 cat exceptions27.txt
 for f in "${dirs[@]}";do awk '$1>=28&&$1<=34' "$f/fast";done
} |sort -u |python3 -B independentNine.py --build |sort -u >"$t/input"
(cd "$t";head -1 "$dir/independentNine.sha256" |sha256sum -c -)
for p in pack36 checkPack36;do
 g++ -O3 -std=c++17 -march=native -DFASTPACK -DELEVEN_SIDE -DINDEPENDENT_NINE "$p.cpp" -o "$t/$p"
done
split -n l/48 "$t/input" "$t/p"
printf '%s\n' "$t"/p?? |xargs -P "${JOBS:-4}" -n1 bash -ec '
 "$t/pack36" "$0.wit" <"$0" >"$0.out" 2>"$0.log"
 "$t/checkPack36" "$0.wit" <"$0" >"$0.checked"
 cmp "$0.out" "$0.checked"'
awk '{a+=$1;b+=$2;c+=$3;d+=$4}END{print NR,a,b,c,d;if(NR!=48)exit 1}' "$t"/p??.log
cat "$t"/p??.out >"$t/out"
cmp leftIndependentNine.txt "$t/out"
(cd "$t";tail -1 "$dir/independentNine.sha256"|sha256sum -c -)
python3 -B independentNine.py --check <"$t/out"
