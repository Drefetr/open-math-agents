#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
b=$(mktemp -d)
trap 'rm -rf "$b"' EXIT
if [[ $# == 0 ]]; then
    t=order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30
    for f in MaxLink.cpp TenLinks.cpp TenPrice.py; do
        if [[ -f "../../../$t/$f" ]]; then
            cp "../../../$t/$f" "$b/$f"
        else
            git show "HEAD:$t/$f" > "$b/$f"
        fi
    done
    sed 's/n<=10/n<=12/' "$b/TenLinks.cpp" > "$b/all.cpp"
    g++ -std=c++17 -O3 "$b/all.cpp" -o "$b/all"
    PYTHONPATH="$b" python3 -B ../../critical_transfer/round3/Seeds.py "$b/seeds"
    "$b/all" > "$b/catalogue"
    inputs=$b
else
    inputs=$1
fi
echo "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a  $inputs/seeds" | sha256sum -c -
echo "e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c  $inputs/catalogue" | sha256sum -c -
python3 -B Caps.py
for n in 28 29; do
    g++ -std=c++17 -O3 -march=native -DORDER=$n Star.cpp -o "$b/check"
    "$b/check" "$inputs/seeds" "$inputs/catalogue"
done
python3 -B Check20.py "$inputs/seeds"
python3 -B Drop11.py "$inputs/seeds"
python3 -B Nine.py "$inputs/seeds"
python3 -B - "$inputs/seeds" <<'PY'
import sys
Z={8:[],9:[]}
for row in open(sys.argv[1]):
    d,*r=map(int,row.split())
    Z[d].append((sum(x.bit_count() for x in r[:d])//2,r[d].bit_count()))
for d,expected in ((8,(12,2)),(9,(16,1))):
    assert (max(x for x,y in Z[d]),min(y for x,y in Z[d]))==expected
    print('Degree',d,'link maximum, heavy minimum',expected)
PY
