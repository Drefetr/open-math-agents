#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
dir=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
case ${1:-} in
 --short) cp elevenSide.txt "$t/input" ;;
 --census|'')
    if [[ ${1:-} == --census ]];then
        d5=$2
        d6=$3
    else
        d5="$t/5";d6="$t/6"
        mkdir "$d5" "$d6"
        bash fastCensus.sh "$d5" 28 5 30
        bash fastCensus.sh "$d6" 28 6 30
    fi
    python3 -B elevenSide.py --padded >"$t/reduced"
    awk '$1>=28&&$1<=30' "$d5/fast" "$d6/fast" >"$t/core"
    awk 'NF!=13||!$13{exit 1}' "$t/core" exceptions27.txt
    sort -u "$t/reduced" exceptions27.txt "$t/core" >"$t/input"
    cmp elevenSide.txt "$t/input" ;;
 *) exit 2 ;;
esac
for name in pack36 checkPack36;do
    g++ -std=c++17 -O3 -march=native -DFASTPACK -DELEVEN_SIDE "$name.cpp" -o "$t/$name"
done
"$t/pack36" "$t/wit" <"$t/input" >"$t/out"
"$t/checkPack36" "$t/wit" <"$t/input" >"$t/checked"
cmp "$t/checked" "$t/out"
python3 -B elevenSide.py --check <"$t/out"
