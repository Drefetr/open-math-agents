#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
if [[ -z "${LINKS:-}" ]]; then
    tmp=$(mktemp -d)
    trap 'rm -rf "$tmp"' EXIT
    t=../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30
    sed 's/n<=10/n<=12/' "$t/TenLinks.cpp" > "$tmp/all.cpp"
    g++ -std=c++17 -O3 -I"$t" "$tmp/all.cpp" -o "$tmp/all"
    python3 -B ../../critical_transfer/round3/Seeds.py "$tmp/seeds"
    "$tmp/all" > "$tmp/catalogue"
    LINKS=$tmp
fi
bash Replay28.sh "$LINKS"
bash Replay29.sh "$LINKS"
python3 -B Replay.py "$@"
