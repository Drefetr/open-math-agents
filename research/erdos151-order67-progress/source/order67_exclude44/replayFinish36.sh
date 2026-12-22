#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
ln -s "$dir/../order67_exclude45" "$t/order67_exclude45"
case ${1:-} in
  --short) ;;
  --marked) cp "$2" "$t/marks" ;;
  '') bash gen36.sh "$t" 7
      mv "$t/7/all" "$t/all"
      bash screen8.sh "$t"
      (cd "$t"; sha256sum -c "$dir/generation7.sha256")
      python3 -B corner8.py nine >"$t/corner"
      bash forceTen.sh "$t" ;;
  *) exit 2 ;;
esac
sha256sum -c packed36.sha256
if [[ ${1:-} != --short ]];then
 (cd "$t"; grep '  marks$' "$dir/triple18.sha256" |sha256sum -c -)
 bash pack36.sh "$t"
 cmp packed36.txt "$t/packed"
fi
python3 -B denseTable.py "$t/dtable.top" 36 >"$t/dtable"
python3 -B transferTable.py >"$t/table"
python3 -B ownerInc.py >"$t/ow"
python3 -B tied37.py >"$t/tied37.txt"
cmp tied37.txt "$t/tied37.txt"
(cd "$t"; grep -E '  (dtable|dtable.top|table|ow)$' "$dir/triple18.sha256" |sha256sum -c -)
for k in 19 20;do
 w="$t/work$k"
 mkdir "$w"
 cp "$t/tied37.txt" "$w"
 python3 -B finish36.py "$k" >"$w/domainPaired36.csv"
 flags=(-O3 -march=native -std=c++17 -DFAMILY38 -DFAMILY36 -DFINISH37 -DTRIPLE36="$k" -DMAXS=9)
 g++ "${flags[@]}" denseWeights.cpp -o "$w/weights"
 g++ "${flags[@]}" cross.cpp -o "$w/x"
 g++ "${flags[@]}" -DSUPPORT36 cross.cpp -o "$w/exact"
 (cd "$w"; ./weights ../dtable <"$dir/packed36.txt" >caps
  ./x ../dtable ../table 100000 0 ../ow <caps >strong)
 cut -d' ' -f1,2,4- "$w/strong" |python3 -B incidence.py >"$w/inc"
 (cd "$w"; ./exact ../dtable ../table 100000 0 ../ow inc <strong >final
  test ! -s final
  sha256sum -c "$dir/finish$k.sha256")
done
python3 -B finish36.py | cmp domainFinish36.csv -
