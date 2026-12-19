#!/usr/bin/env bash
# Either generate both matched tables, or check two cached files r125 and r126.
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
if (( $# > 1 )); then echo 'usage: bash replay.sh [matched-directory]' >&2; exit 2; fi
cache=
if (( $# )); then cache=$(realpath "$1"); fi
cd "$(dirname "$0")"
b=$(mktemp -d)
trap 'rm -rf "$b"' EXIT
for test in CheckCycles Crossing CheckCrossing Pure CheckPure CheckLocal Check; do
    python3 -B "$test.py"
done
g++ -std=c++17 -O3 Verify.cpp -o "$b/Verify"
if [[ -z $cache ]]; then
    t=../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30
    sed 's/n<=10/n<=12/' "$t/TenLinks.cpp" > "$b/all.cpp"
    g++ -std=c++17 -O3 -I"$t" "$b/all.cpp" -o "$b/all"
    python3 -B ../../critical_transfer/round3/Seeds.py "$b/seeds"
    "$b/all" > "$b/catalogue"
    echo "8e6bafd71376af18acdd2c91489f27a5ee7227054081c1977a6b2ceb8c7e7d5a  $b/seeds" | sha256sum -c -
    echo "e4a25aab130ba8121227b15d9bbd20daad471bba24c79b163735a4bb4afc327c  $b/catalogue" | sha256sum -c -
    for src in Transfer Match; do
        g++ -std=c++17 -O3 -march=native "$src.cpp" -o "$b/$src"
    done
    for d in 10 11 12; do
        awk -v n="$d" 'NF==n' "$b/catalogue" > "$b/c$d"
    done
fi
for M in 125 126; do
    if [[ -z $cache ]]; then
        "$b/Transfer" - "$b/seeds" "$M" > "$b/small"
        for d in 10 11 12; do
            "$b/Transfer" "$b/c$d" "$b/small" "$M" > "$b/d$d" &
            pid[$d]=$!
        done
        for d in 10 11 12; do wait "${pid[$d]}"; done
        cat "$b"/{small,d10,d11,d12} > "$b/raw"
        "$b/Match" "$b/raw" > "$b/filtered"
        f="$b/filtered"
    else
        f="$cache/r$M"
    fi
    if [[ $M == 125 ]]; then
        digest=fb2a353ebfde403e93c257f1e9065253436adce4513d2f02cd74a8b13b633c79
        prices=Strict125.txt
    else
        digest=0844a8bc60b0bab0bc7afa04aa11707e044d88d195b9a4c7d9b172c0b32cc124
        prices=Prices126.txt
    fi
    echo "$digest  $f" | sha256sum -c -
    "$b/Verify" "$M" "$f" "$prices" >> "$b/out"
done
(echo edges,id,upper_bound; sort -t, -k1,1n -k2,2n "$b/out") > "$b/margins"
cmp Margins.csv "$b/margins"
echo 'All 57 scores reproduced.'
python3 -B Check.py
