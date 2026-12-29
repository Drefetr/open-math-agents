#!/bin/bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
ulimit -v 1048576
run() ( ulimit -t 210; timeout 220 python3 -B "$@" )
case "${1:-}" in
    --pins)
        ref=736e4dd701197677d71b6e7b4c063487752edb1f:RamseyRelative/Parallel/41-third
        for f in verify.py Projection.json; do git show "$ref/$f" > "$tmp/$f"; done
        run "$tmp/verify.py" "$tmp/Projection.json"
        bash ../48-synthesis/projection.sh
        ;;
    "") ;;
    *) exit 1 ;;
esac
for name in 13 bipartite andrasfai0 andrasfai1 andrasfai2 cheap 35 permuted; do
    run examples.py "$name" > "$tmp/$name.input"
    extra=()
    if [[ $name == 35 ]]; then extra=(--eligible ../48-synthesis/Eligible.txt); fi
    run verify.py "$tmp/$name.input" "${extra[@]}" --check "$name.json" > "$tmp/$name.out"
    cmp "$tmp/$name.out" "$name.json"
    echo "$name checked"
done
run controls.py "$tmp"
