#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
b=$(mktemp -d "${TMPDIR:-/tmp}/order26-XXXXXXXX")
export TMPDIR="$b"
trap 'rm -rf "$b"' EXIT
sha256sum -c Inputs.sha256
t=../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30
# Only extend the outer order loop in the historical catalogue generator.
sed 's/n<=10/n<=12/' "$t/TenLinks.cpp" > "$b/all.cpp"
g++ -std=c++17 -O3 -I"$t" "$b/all.cpp" -o "$b/all"
g++ -std=c++17 -O3 Large.cpp -o "$b/big"
g++ -std=c++17 -O3 Links.cpp -o "$b/links"
python3 -B ../round3/Seeds.py "$b/seeds"
echo "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a  $b/seeds" | sha256sum -c -
"$b/links" "$b/seeds" "$b/small" "$b/oriented"
(
    "$b/all" > "$b/catalogue"
    echo "e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c  $b/catalogue" | sha256sum -c -
    for m in 112 114 116; do
        "$b/big" "$b/catalogue" "$b/small" "$m" > "$b/large$m"
    done
) &
big=$!
"$b/links" "$b/seeds" "$b/freesmall" "$b/freeraw" free
python3 -B Path26.py
python3 -B Exterior.py
python3 -B Overlap.py
python3 -B Pair.py "$b/seeds" "$b/oriented"
g++ -O3 -std=c++17 ../round4/Sparse.cpp -o "$b/sparse"
"$b/sparse" > "$b/sparse.txt"
cmp "$b/sparse.txt" ../round4/Sparse.txt
python3 -B PairColour.py "$b/seeds" "$b/oriented" "$b/pairsmall" "$b/pairoriented"
wait "$big"
python3 -B Floor.py "$b"
python3 -B Residual.py "$b/pairsmall"
python3 -B Verify.py "$b"
python3 -B Join.py "$b"
for f in Records.csv Summary.csv Origins26.csv Union.csv; do cmp "$b/$f" "$f"; done
echo 'All order-26 checks passed.'
