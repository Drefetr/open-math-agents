#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

for source in differences products; do
    g++ -std=c++17 -O3 -Wall -Wextra -Werror -march=native "$source.cpp" -o "$work/$source"
    "$work/$source" < graphs.txt
done
python3 -B check.py
python3 -B outputs.py graph60.txt
python3 -B degree_dp.py
python3 -B envelope.py
python3 -B paths.py
python3 -B audit_paths.py

if [[ ${1:-} == --lean ]]; then
    export LEAN_PATH="$work"
    lean --version
    for module in Rank106 Sixteen; do
        lean -DwarningAsError=true -o "$work/$module.olean" "$module.lean"
        leanchecker "$module"
        leanchecker --fresh "$module"
    done
fi
