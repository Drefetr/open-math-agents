#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
case ${1:-} in
  --short) ;;
  --census) mkdir "$t"/{6,7}
            cp "$2"/{bases,fast} "$t/6/"
            cp "$3"/{bases,fast} "$t/7/" ;;
  '') for d in 6 7;do
       mkdir "$t/$d";bash fastCensus.sh "$t/$d" 28 "$d" 33
      done ;;
  *) exit 2 ;;
esac
tail -1 finishTen.sha256 |sha256sum -c -
if [[ ${1:-} != --short ]];then
 (cd "$t";head -4 "$dir/finishTen.sha256"|sha256sum -c -)
 for d in 6 7;do
    for e in {28..33};do
       sub="$t/$d/$e";mkdir "$sub"
       awk -v e="$e" '$1==e' "$t/$d/fast" >"$sub/fast"
       bash fastPack.sh "$sub" "$e" "$((83-2*e))"
    done
    cat "$t/$d"/{28..33}/fast | cmp - "$t/$d/fast"
 done
 cat "$t"/{6,7}/{28..33}/packed | cmp - packedTen.txt
fi
python3 -B - "$t" <<'PY'
from pathlib import Path
from collections import defaultdict
import sys,csv
dst=Path(sys.argv[1])
with open('domainContact35.csv') as f:
    header,*rows=csv.reader(f)
for e in range(28,34):
    test=[40+int(r[8])-2*int(r[9]) for r in rows if r[0]=='heavy10' and int(r[-1])==e]
    assert test and max(test)==82-2*e
groups=defaultdict(list)
for line in open('packedTen.txt'):
    e,*a=map(int,line.split())
    assert len(a)==12
    groups[max(x.bit_count() for x in a),e].append(line)
assert {k:len(v) for k,v in groups.items()}=={(6,30):1,(6,33):3,(7,32):1,(7,33):3}
for (d,e),lines in groups.items():
    (dst/f'g{d}{e}').write_text(''.join(lines))
PY
flags=(-std=c++17 -O3 -march=native)
g++ "${flags[@]}" verifyHybrid.cpp -o "$t/verify"
"$t/verify" "$t/g630" cert630.txt 30 22
"$t/verify" "$t/g633" cert633.txt 33 16
"$t/verify" "$t/g732" cert732.txt 32 18
g++ "${flags[@]}" directTen.cpp -o "$t/direct"
"$t/direct" <"$t/g733"
python3 -B denseTable.py "$t/dtable.top" 36 >"$t/dtable"
python3 -B transferTable.py >"$t/table"
(cd "$t";grep -E '  (dtable|dtable.top|table)$' "$dir/triple18.sha256" |sha256sum -c -)
flags+=(-DHEAVY33 -DFAMILY38 -DFASTHEADS)
g++ "${flags[@]}" denseWeights.cpp -o "$t/weights"
g++ "${flags[@]}" transfer.cpp -o "$t/transfer"
"$t/weights" "$t/dtable" <"$t/g733" >"$t/caps"
test "$(wc -l <"$t/caps")" = 3
"$t/transfer" "$t/dtable" "$t/table" 100000 <"$t/caps" >"$t/final"
test ! -s "$t/final"
