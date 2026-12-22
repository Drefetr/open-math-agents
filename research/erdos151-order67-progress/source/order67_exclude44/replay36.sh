#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
bash build36.sh "$t"
if [[ ${1:-} == --regular ]];then
  mkdir "$t/6"
  cp regular36.txt "$t/6/all"
else
  bash gen36.sh "$t"
  cmp regular36.txt "$t/6/all"
  (cd "$t";sha256sum -c "$dir/census36.sha256")
  bash measure36.sh "$t"
  cmp balance36.csv "$t/balance36.csv"
fi
python3 -B - <<'PY'
import csv
rows=[r for r in csv.DictReader(open("domain37.csv")) if r["choice"]=="heavy10" and r["residual_edges"]=="36"]
assert len(rows)==336 and max(40+int(r["weight"])-2*int(r["link_edges"]) for r in rows)==10
PY
python3 -B tied37.py | cmp tied37.txt -
"$t/orient36" 8 5000 <"$t/6/all" >"$t/6/scr"
"$t/denseWeights" "$t/dtable" <"$t/6/scr" >"$t/6/caps"
"$t/cross" "$t/dtable" "$t/table" 100000 0 "$t/ow" <"$t/6/caps" >"$t/6/strong"
python3 -B incidence.py <"$t/6/strong" >"$t/6/inc"
"$t/cross" "$t/dtable" "$t/table" 100000 0 "$t/ow" "$t/6/inc" <"$t/6/strong" >"$t/6/last"
python3 -B incidence.py <"$t/6/last" >"$t/6/inc9"
bash check36.sh "$t"
cmp pair36.txt "$t/6/final"
(cd "$t";sha256sum -c "$dir/regular36.sha256")
g++ -O3 -std=c++17 verifyCost36.cpp -o "$t/check"
"$t/check"
if [[ ${1:-} != --regular ]];then python3 -B domain36.py | cmp domain36.csv -;fi
