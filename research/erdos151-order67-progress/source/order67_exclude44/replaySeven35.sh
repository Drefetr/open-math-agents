#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
dir=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
case ${1:-} in
 --short) cp packedSeven35.txt "$t/packed" ;;
 '') bash fastCensus.sh "$t" 35 7
     bash fastPack.sh "$t" 35 13
     cmp "$t/packed" packedSeven35.txt
     (cd "$t";head -2 "$dir/seven35.sha256"|sha256sum -c -) ;;
 *) exit 2 ;;
esac
python3 -B denseTable.py "$t/dtable.top" 36 >"$t/dtable"
python3 -B transferTable.py >"$t/table"
python3 -B ownerInc.py >"$t/ow"
python3 -B tied37.py | cmp tied37.txt -
(cd "$t";grep -E '  (dtable|dtable.top|table|ow)$' "$dir/triple18.sha256" |sha256sum -c -)
flags=(-std=c++17 -O3 -march=native -DHEAVY35 -DFAMILY38 -DFASTHEADS)
g++ "${flags[@]}" denseWeights.cpp -o "$t/weights"
g++ "${flags[@]}" cross.cpp -o "$t/x"
g++ "${flags[@]}" -DSUPPORT36 -DFINISH37 cross.cpp -o "$t/exact"
"$t/weights" "$t/dtable" <"$t/packed" >"$t/caps"
"$t/x" "$t/dtable" "$t/table" 100000 0 "$t/ow" <"$t/caps" >"$t/strong"
python3 -B incidence.py <"$t/strong" >"$t/inc"
"$t/exact" "$t/dtable" "$t/table" 100000 0 "$t/ow" "$t/inc" <"$t/strong" >"$t/final"
test ! -s "$t/final"
(cd "$t";tail -n+3 "$dir/seven35.sha256"|sha256sum -c -)
