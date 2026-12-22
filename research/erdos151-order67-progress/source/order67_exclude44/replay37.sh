#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
python3 -B boundary37.py
python3 -B denseTable.py "$tmp/dtable.top" >"$tmp/dtable"
python3 -B transferTable.py >"$tmp/table"
python3 -B ownerInc.py >"$tmp/ow"
if [[ ${1:-} == --short ]];then
    g++ -O3 -std=c++17 -march=native -DFAMILY38 -DFAMILY37 cross.cpp -o "$tmp/cross"
    cp candidates37.txt "$tmp/pass"
    split -n l/64 "$tmp/pass" "$tmp/part"
    for f in "$tmp"/part??;do mv "$f" "$tmp/start${f: -2}.pass";touch "$tmp/start${f: -2}";done
else
    bash gen37.sh "$tmp"
    bash start37.sh "$tmp"
    (cd "$tmp";sha256sum -c "$dir/gen37.sha256")
    cmp candidates37.txt "$tmp/pass"
fi
bash strong37.sh "$tmp"
cmp last37.txt "$tmp/final"
python3 -B incidence.py <"$tmp/final" >"$tmp/inc"
"$tmp/cross" "$tmp/dtable" "$tmp/table" 100000 0 "$tmp/ow" "$tmp/inc" <"$tmp/final" >"$tmp/last"
cmp unresolved37.txt "$tmp/last"
python3 -B tied37.py | cmp tied37.txt -
g++ -O3 -std=c++17 -march=native -DFAMILY38 -DFAMILY37 -DFINISH37 cross.cpp -o "$tmp/end"
"$tmp/end" "$tmp/dtable" "$tmp/table" 100000 0 "$tmp/ow" "$tmp/inc" <"$tmp/final" >"$tmp/res"
test ! -s "$tmp/res"
(cd "$tmp";sha256sum -c "$dir/proof37.sha256")
python3 -B domain37.py | cmp domain37.csv -
