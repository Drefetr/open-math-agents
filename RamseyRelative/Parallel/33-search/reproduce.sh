#!/bin/sh
# Run from this directory. Optional argument is the pinned Parallel overlay.
set -eu
here=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if [ "$#" -eq 0 ]; then
    python3 -B check.py > "$tmp/new"
    diff -u Replay.txt "$tmp/new"
    python3 -B amplify.py > "$tmp/small"
    diff -u Amplify.txt "$tmp/small"
    for name in eight pack two; do
        set --
        if [ "$name" != pack ]; then set -- --bound 2; fi
        python3 -B search.py "inputs/$name.json" --nodes 20000 "$@" > "$tmp/$name"
        cmp "proofs/$name.json" "$tmp/$name"
        echo "$name matched"
    done
else
    prior=$(cd "$1" && pwd)
    src="$prior/21-search"
    syn="$here/../24-synthesis"
    (cd "$src" && sh regenerate.sh) > "$tmp/old"
    python3 -B "$syn/cross.py" "$prior" > "$tmp/cross"
    diff -u "$syn/Cross.txt" "$tmp/cross"
    echo 'Cross.txt matched' >> "$tmp/old"
    python3 -B controls.py "$prior" >> "$tmp/old"
    python3 -B check.py --prior "$prior" >> "$tmp/old"
    diff -u Controls.txt "$tmp/old"
    python3 -B "$src/pairs.py" 2 > "$tmp/pair2.json"
    for name in edge cycle5 overlap pair pair2; do
        host="$src/inputs/$name.json"
        if [ "$name" = pair2 ]; then host="$tmp/pair2.json"; fi
        python3 -B search.py "$host" --nodes 20000 > "$tmp/$name"
        cmp "proofs/$name.json" "$tmp/$name"
        echo "$name matched"
    done
fi
