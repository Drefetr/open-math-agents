#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d)
export tmp
trap 'rm -rf "$tmp"' EXIT
build(){ g++ -std=c++17 -O3 -march=native "$1.cpp" -o "$tmp/$1"; }
stage(){
 split -n l/"$1" "$tmp/$2" "$tmp/$2.part"
 printf '%s\n' "$tmp"/"$2".part?? | xargs -P "${JOBS:-7}" -n1 bash -ec "$3"' <"$0" >"$0.result" 2>"$0.log"'
 cat "$tmp"/"$2".part??.result >"$tmp/$4"
 awk '{for(i=1;i<=NF;i++)s[i]+=$i}END{for(i=1;i<=NF;i++)printf "%d ",s[i];print ""}' "$tmp"/"$2".part??.log
}
for name in dense denseCanon denseWeights transfer cross;do build "$name";done
python3 -B denseLinks.py >"$tmp/denseLinks"
python3 -B denseTable.py >"$tmp/dtable"
python3 -B transferTable.py >"$tmp/table"
python3 -B ownerInc.py >"$tmp/ow"
if [[ ${1:-} != --short ]];then
 awk '{i=NR%32;print >("'"$tmp"'/part"i)}' "$tmp/denseLinks"
 seq 0 31 |xargs -P "${JOBS:-7}" -n1 bash -ec 'set -o pipefail; "$tmp/dense" 39 <"$tmp/part$0" 2>"$tmp/log$0" |awk "\$1==39" | "$tmp/denseCanon" >"$tmp/rep$0"'
 awk '$1==39{a+=$2;b+=$3;c+=$4}END{print a,b,c}' "$tmp"/log*
 sort -u "$tmp"/rep* >"$tmp/all"
 "$tmp/denseWeights" "$tmp/dtable" <"$tmp/all" >"$tmp/caps"
 stage 16 caps '"$tmp/transfer" "$tmp/dtable" "$tmp/table" 3000' pass
 stage 16 pass '"$tmp/cross" "$tmp/dtable" "$tmp/table" 10000 0' cpass
 cmp candidates39.txt "$tmp/cpass"
else
 cp candidates39.txt "$tmp/cpass"
fi
stage 12 cpass '"$tmp/cross" "$tmp/dtable" "$tmp/table" 100000 0' end
cmp centers39.txt "$tmp/end"
stage 8 end '"$tmp/cross" "$tmp/dtable" "$tmp/table" 100000 0 "$tmp/ow"' final
cmp last39.txt "$tmp/final"
python3 -B incidence.py <"$tmp/final" >"$tmp/lastinc"
"$tmp/cross" "$tmp/dtable" "$tmp/table" 100000 0 "$tmp/ow" "$tmp/lastinc" <"$tmp/final" >"$tmp/unresolved"
test ! -s "$tmp/unresolved"
if [[ ${1:-} != --short ]];then
 (cd "$tmp";sha256sum denseLinks dtable table ow all caps pass cpass end final lastinc) | diff -u transfer.sha256 -
fi
echo "39 edges excluded"
