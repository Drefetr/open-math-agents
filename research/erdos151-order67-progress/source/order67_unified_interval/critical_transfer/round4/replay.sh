#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
d=$(mktemp -d "$PWD/.verify-XXXXXXXX")
export TMPDIR="$d"
trap 'rm -rf "$d"' EXIT
g++ -std=c++17 -O3 Links.cpp -o "$d/links"
python3 -B ../round3/Seeds.py "$d/seeds"
echo "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a  $d/seeds" | sha256sum -c -
"$d/links" "$d/seeds" "$d/small" "$d/raw"
python3 -B Floor.py "$d/small" | diff -u Floor.csv -
if [[ ${1:-} == --floor ]]; then
    echo "No 108-edge witness."
    exit 0
fi
python3 -B Uniform.py "$d/seeds" "$d/raw" | diff -u Uniform.csv -
t=../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30
# Same maximal graphs and deletion recursion, extending the outer loop by two.
sed 's/n<=10/n<=12/' "$t/TenLinks.cpp" > "$d/all.cpp"
g++ -std=c++17 -O3 -I"$t" "$d/all.cpp" -o "$d/all"
g++ -std=c++17 -O3 Large.cpp -o "$d/large"
g++ -std=c++17 -O3 Sparse.cpp -o "$d/sparse"
(
    "$d/all" > "$d/catalogue"
    echo "e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c  $d/catalogue" | sha256sum -c -
    "$d/large" "$d/catalogue" > "$d/columns"
    echo "3731ddae1808ca31ba7392e51253e7aaf2ead62d1ed8c2f9a5a756047b46914e  $d/columns" | sha256sum -c -
) &
big=$!
"$d/sparse" > "$d/sparse.txt" &
sparse=$!
python3 -B LightStar.py "$d/seeds" > "$d/star"
python3 -B Sparse.py "$d/small"
wait "$sparse"
cmp "$d/sparse.txt" Sparse.txt
wait "$big"
python3 -B Verify.py "$d/small" "$d/columns" "$d/Survivors.csv"
cmp Survivors.csv "$d/Survivors.csv"
python3 -B Transfer.py "$d/Survivors.csv" "$d/Union.csv"
cmp Union.csv "$d/Union.csv"
python3 -B Masks.py "$d/Union.csv" "$d/Masks.csv"
cmp Masks.csv "$d/Masks.csv"
echo "All population, union and mask checks passed."
