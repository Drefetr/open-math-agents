#!/usr/bin/env bash
# The earlier e=35 result is a dependency. This covers every other density.
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
dir=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
python3 -B twoContactBounds.py
if [[ ${1:-} == --short ]];then
  cp pairedNoEight.txt "$t/pass"
else
  case ${1:-} in
    --census) cp "$2"/{bases,fast} "$t/" ;;
    "") bash fastCensus.sh "$t" 28 8 34 ;;
    *) exit 2 ;;
  esac
  python3 -B - "$t/bases" <<'PY' >"$t/top"
import sys
for line in open(sys.argv[1]):
    d,*rows=map(int,line.split())
    assert d==len(rows)==8
    if sum(m.bit_count() for m in rows)==28:
        print(line,end='')
PY
  test "$(wc -l <"$t/top")" = 2
  for p in dense denseCanon;do
    g++ -std=c++17 -march=native -O3 -DFASTHEADS "$p.cpp" -o "$t/$p"
  done
  "$t/dense" 36 <"$t/top" | "$t/denseCanon" | sort -u >"$t/upper"
  python3 -B corner8.py eight35 >"$t/corner"
  g++ -std=c++17 -march=native -O3 -DFASTHEADS -DEIGHT35 corner8.cpp -o "$t/pair"
  cat "$t/fast" "$t/upper" | "$t/pair" "$t/corner" 2000 >"$t/pass"
  (cd "$t";sha256sum -c "$dir/noEight.sha256")
  cmp pairedNoEight.txt "$t/pass"
fi
awk '$1<32||$1>34{exit 1}' "$t/pass"
for e in 32 33 34;do
  awk -v e="$e" '$1==e' "$t/pass" >"$t/in"
  for p in pack36 checkPack36;do
    g++ -std=c++17 -march=native -O3 -DRESIDUAL_EDGES="$e" -DROW_GOAL="$((86-2*e))" "$p.cpp" -o "$t/$p"
  done
  "$t/pack36" "$t/wit" <"$t/in" >"$t/packed"
  "$t/checkPack36" "$t/wit" <"$t/in" >"$t/checked"
  cmp "$t/packed" "$t/checked"
  test ! -s "$t/packed"
done
