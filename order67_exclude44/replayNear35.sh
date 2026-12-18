#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
python3 -B - <<'PY'
from csv import reader
rows = [tuple(map(int,r[1:])) for r in reader(open('domainContact35.csv'))
        if r[0]=='any10' and r[-1]=='35']
assert len(rows)==657
cap = lambda r: 40+r[7]-2*r[8]
assert max(map(cap,rows))==18
assert all(r[7]==0 for r in rows if cap(r)==18)
PY
if [[ ${1:-} != --certificates ]];then
 bash genNear35.sh "$t"
 bash passNear35.sh "$t"
 (cd "$t";sha256sum -c "$dir/near35.sha256")
 cmp near35.txt "$t/packed"
fi
g++ -O3 -std=c++17 verifyNear35.cpp -o "$t/verify"
"$t/verify"
