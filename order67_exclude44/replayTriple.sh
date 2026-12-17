#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
python3 -B denseTable.py "$t/dtable.top" 36 >"$t/dtable"
python3 -B transferTable.py >"$t/table"
python3 -B ownerInc.py >"$t/ow"
python3 -B tied37.py | cmp tied37.txt -
if [[ ${1:-} == --short ]];then
 cp triple18.txt "$t/caps18"
else
 bash gen36.sh "$t" 7
 mv "$t/7/all" "$t/all"
 bash screen8.sh "$t"
 (cd "$t";sha256sum -c "$dir/generation7.sha256")
 python3 -B corner8.py nine >"$t/corner"
 bash forceTen.sh "$t"
 bash weightTriple.sh "$t" 18
 cmp triple18.txt "$t/caps18"
fi
bash runTriple.sh "$t" 18
test ! -s "$t/pass18"
if [[ ${1:-} == --short ]];then
 (cd "$t"; tail -n +4 "$dir/triple18.sha256" | sha256sum -c -)
else
 (cd "$t";sha256sum -c "$dir/triple18.sha256")
fi
for k in 19 20;do
 if [[ ${1:-} == --short ]];then
   cp "preTriple$k.txt" "$t/pre$k"
   g++ -std=c++17 -O3 -march=native -DFAMILY38 -DFAMILY36 -DFINISH37 -DTRIPLE36="$k" -DMAXS=4 cross.cpp -o "$t/cross$k"
 else
   bash profileTriple.sh "$t" "$k"
   bash lowTriple.sh "$t" "$k" 4
   cmp "preTriple$k.txt" "$t/pre$k"
 fi
 bash strongTriple.sh "$t" "$k"
 bash exactTriple.sh "$t" "$k"
 test ! -s "$t/final$k"
done
if [[ ${1:-} == --short ]];then
 (cd "$t";grep -Ev '  (low|profiles)' "$dir/lowerTriple.sha256" |sha256sum -c -)
else
 (cd "$t";sha256sum -c "$dir/lowerTriple.sha256")
 python3 -B countTriple.py "$t" | cmp countsTriple36.csv -
fi
python3 -B countTriple.py | cmp domainTriple36.csv -
