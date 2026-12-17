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
