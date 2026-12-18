#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
dir=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
case ${1:-} in
 --short)
    for d in 6 7 8;do
       mkdir "$t/$d"
       case $d in 6) name=Six;; 7) name=Seven;; 8) name=Eight;; esac
       cp "packed${name}34.txt" "$t/$d/packed"
       (cd "$t/$d"; tail -1 "$dir/layer${d}34.sha256" | sha256sum -c -)
    done
    (cd "$t";mkdir -p 5/30;cp "$dir/packedFive30.txt" 5/30/packed
     cd 5;tail -1 "$dir/layer530.sha256" | sha256sum -c -) ;;
 '')
    for d in 6 7 8;do
       mkdir "$t/$d"
       bash fastCensus.sh "$t/$d" 34 "$d"
       if [[ $d == 6 ]];then goal=21;else goal=15;fi
       bash fastPack.sh "$t/$d" 34 "$goal"
       (cd "$t/$d"; sha256sum -c "$dir/layer${d}34.sha256")
    done
    mkdir "$t/5"
    bash fastCensus.sh "$t/5" 28 5 30
    for e in 28 29 30;do
       mkdir "$t/5/$e"
       grep "^$e " "$t/5/fast" >"$t/5/$e/fast"
       bash fastPack.sh "$t/5/$e" "$e" "$((83-2*e))"
    done
    (cd "$t/5";sha256sum -c "$dir/layer530.sha256") ;;
 *) exit 2 ;;
esac
g++ -std=c++17 -O3 -march=native verifyHybrid.cpp -o "$t/verify"
"$t/verify" "$t/5/30/packed" certFive30.txt 30 22
"$t/verify" "$t/6/packed" certSix34.txt 34 20
python3 -B denseTable.py "$t/dtable.top" 36 >"$t/dtable"
python3 -B transferTable.py >"$t/table"
python3 -B ownerInc.py >"$t/ow"
(cd "$t";grep -E '  (dtable|dtable.top|table|ow)$' "$dir/triple18.sha256" |sha256sum -c -)
flags=(-std=c++17 -O3 -march=native -DHEAVY34 -DFAMILY38 -DFASTHEADS)
g++ "${flags[@]}" denseWeights.cpp -o "$t/weights"
g++ "${flags[@]}" cross.cpp -o "$t/x"
cat "$t"/{7,8}/packed |"$t/weights" "$t/dtable" >"$t/caps"
test "$(wc -l <"$t/caps")" = 9
"$t/x" "$t/dtable" "$t/table" 100000 0 "$t/ow" <"$t/caps" >"$t/strong"
test ! -s "$t/strong"
