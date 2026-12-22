#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
mkdir "$t/work"
ln -s "$dir/../order67_exclude45" "$t/order67_exclude45"
case ${1:-} in
  --short) ;;
  --screened) cp "$2" "$t/scr" ;;
  '') bash gen36.sh "$t" 7
      mv "$t/7/all" "$t/all"
      bash screen8.sh "$t"
      (cd "$t"; sha256sum -c "$dir/generation7.sha256") ;;
  *) exit 2 ;;
esac
if [[ ${1:-} != --short ]];then
 (cd "$t"; grep '  scr$' "$dir/generation7.sha256" | sha256sum -c -)
 sed 's/^36 /0 /' "$t/scr" >"$t/unmarked"
fi
python3 -B denseTable.py "$t/dtable.top" 36 >"$t/dtable"
python3 -B transferTable.py >"$t/table"
(cd "$t"; grep -E '  (dtable|dtable.top|table)$' "$dir/triple18.sha256" | sha256sum -c -)
flags=(-std=c++17 -O3 -DFAMILY38 -DFAMILY36 -DTRIPLE36=19 -DMAXS=6)
g++ "${flags[@]}" denseWeights.cpp -o "$t/weights"
g++ "${flags[@]}" transfer.cpp -o "$t/local"
for i in 0 1;do
 python3 -B domainSeven19.py "$i" >"$t/work/domainPaired36.csv"
 (
 cd "$t/work"
 if [[ ${1:-} != --short ]];then
   ../weights ../dtable <../unmarked >caps
   cmp caps "$dir/seven19.txt"
 fi
 awk 'NF!=15||$1!=36||$2!=8||$3!=0{exit 1} END{if(NR!=70)exit 1}' "$dir/seven19.txt"
 cut -d' ' -f1,2,4- "$dir/seven19.txt" | ../local ../dtable ../table 100000 >pass
 test ! -s pass
 )
done
python3 -B domainSeven19.py | cmp domainSeven19.csv -
