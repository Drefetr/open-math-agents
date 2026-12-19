#!/usr/bin/env bash
# Run from anywhere. Temporary products stay beneath this directory.
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
tmp=$(mktemp -d "$PWD/Check.XXXXXXXX")
trap 'rm -rf "$tmp"' EXIT
export TMPDIR="$tmp"
check() {
    local name="$1"
    shift
    "$@" >"$tmp/$name"
    diff -u "$name" "$tmp/$name"
    echo "Checked $name"
}
for f in PureSix Seven Eight; do
    g++ -O3 -std=c++17 "$f.cpp" -o "$tmp/$f"
    check "$f.txt" "$tmp/$f"
done
check EightAudit.txt bash EightAudit.sh
check Pure.txt python3 -B Pure.py
check Profiles.txt python3 -B Profiles.py
check MixedGraph.csv python3 -B MixedGraph.py
python3 -B Project.py "$tmp" >"$tmp/Results.txt"
for f in Projection.csv u{3,2,1,0}.csv Centres.csv Results.txt; do
    diff -u "$f" "$tmp/$f"
done
cat "$tmp/Results.txt"
