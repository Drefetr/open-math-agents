#!/bin/sh
# Run in this directory. All regenerated files go outside the checkout.
set -eu
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python3 -B pairs.py 2 > "$tmp/pair2.json"
for name in edge cycle5 overlap pair pair2
do
    input="inputs/$name.json"
    set --
    case "$name" in
        edge|cycle5) set -- --legacy ;;
        pair2) input="$tmp/pair2.json" ;;
    esac
    python3 -B search.py "$input" "$@" > "$tmp/$name.json.out"
    diff -u "proofs/$name.json" "$tmp/$name.json.out"
    echo "$name proofs reproduced"
done
python3 -B check.py > "$tmp/checks"
diff -u Checks.txt "$tmp/checks"
echo 'All replays matched'
