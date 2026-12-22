#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
t=$(mktemp -d)
trap 'rm -rf "$t"' EXIT
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
if [[ ${1:-} == --certificates ]];then
 g++ -O3 -std=c++17 verifyCost36.cpp -o "$t/check"
 "$t/check" seven
 exit 0
fi
if [[ ${1:-} == --short ]];then
 cp candidates7.txt "$t/pass"
 g++ -O3 -std=c++17 -march=native -DNINE7 corner8.cpp -o "$t/pair"
 g++ -O3 -std=c++17 -march=native orient36.cpp -o "$t/orient"
else
 bash gen36.sh "$t" 7
 mv "$t/7/all" "$t/all"
 bash screen8.sh "$t"
 (cd "$t"; sha256sum -c "$dir/generation7.sha256")
fi
python3 -B corner8.py nine >"$t/corner"
if [[ ${1:-} != --short ]];then
 bash corners7.sh "$t"
 cmp candidates7.txt "$t/pass"
fi
"$t/pair" "$t/corner" 100000 <"$t/pass" >"$t/deep"
"$t/orient" 1 1000000 <"$t/deep" >"$t/last"
(cd "$t"; sha256sum -c "$dir/paired7.sha256")
python3 -B denseTable.py "$t/dtable.top" 36 >"$t/dtable"
python3 -B transferTable.py >"$t/table"
python3 -B ownerInc.py >"$t/ow"
python3 -B tied37.py | cmp tied37.txt -
bash nineOnly.sh "$t"
cmp selected7.txt "$t/strong"
bash exact7.sh "$t"
cmp paired7.txt "$t/res"
(cd "$t"; sha256sum -c "$dir/proof7.sha256")
g++ -O3 -std=c++17 verifyCost36.cpp -o "$t/check"
"$t/check" seven
