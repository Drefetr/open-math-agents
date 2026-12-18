#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
selector=$1
prefix=$2
manifest=$3
domain=$4
shift 4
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
python3 -B denseTable.py "$t/dtable.top" 36 >"$t/dtable"
python3 -B transferTable.py >"$t/table"
python3 -B ownerInc.py >"$t/ow"
python3 -B tied37.py >"$t/tied37.txt"
cmp tied37.txt "$t/tied37.txt"
(cd "$t"; grep -E '  (dtable|dtable.top|table|ow)$' "$dir/triple18.sha256" |sha256sum -c -)
if [[ ${1:-} != --short ]];then
 (cd "$t"; grep '  marks$' "$dir/triple18.sha256" |sha256sum -c -)
fi
for k in 19 20;do
 w="$t/work$k"
 mkdir "$w"
 cp "$t/tied37.txt" "$w"
 python3 -B "$selector" "$k" >"$w/domainPaired36.csv"
 flags=(-O3 -march=native -std=c++17 -DFAMILY38 -DFAMILY36 -DFINISH37 -DTRIPLE36="$k" -DMAXS=9)
 g++ "${flags[@]}" cross.cpp -o "$w/x"
 if [[ ${1:-} == --short ]];then
    cp "${prefix}$k.txt" "$w/pre"
 else
    g++ "${flags[@]}" denseWeights.cpp -o "$w/weights"
    (cd "$w"
     ./weights ../dtable <../marks >caps
     split -n l/64 caps part
     printf '%s\n' part?? |xargs -P "${JOBS:-8}" -n1 bash -ec './x ../dtable ../table 8000 0 ../ow <"$0" >"$0.pre" 2>"$0.log"'
     cat part??.pre >pre
     awk '{a+=$1;b+=$2}END{print NR,a,b}' part??.log
     cmp pre "$dir/${prefix}$k.txt")
 fi
 (cd "$w"; ./x ../dtable ../table 100000 0 ../ow <pre >strong)
 g++ "${flags[@]}" -DSUPPORT36 cross.cpp -o "$w/exact"
 cut -d' ' -f1,2,4- "$w/strong" |python3 -B incidence.py >"$w/inc"
 (cd "$w"; ./exact ../dtable ../table 100000 0 ../ow inc <strong >final)
 test ! -s "$w/final"
 (cd "$w"
  if [[ ${1:-} == --short ]];then
    grep -v "  caps$" "$dir/${manifest}$k.sha256" | sha256sum -c -
  else
    sha256sum -c "$dir/${manifest}$k.sha256"
  fi)
done
python3 -B "$selector" | cmp "$domain" -
