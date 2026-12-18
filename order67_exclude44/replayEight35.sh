#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
dir=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export tmp LC_ALL=C PYTHONDONTWRITEBYTECODE=1
case "${1:-}" in
  --short) cp pairedEight35.txt "$tmp/pass" ;;
  "")
    for name in dense denseCanon;do
      g++ -std=c++17 -O3 -march=native -DFASTHEADS "$name.cpp" -o "$tmp/$name"
    done
    # Eight internal neighbours all have a neighbour among these eight.
    # This already forces the 36-edge base threshold of four edges.
    python3 -B denseLinks.py 36 |awk '$1==8' >"$tmp/bases"
    test "$(wc -l <"$tmp/bases")" = 279
    split -l 1 "$tmp/bases" "$tmp/b"
    printf '%s\n' "$tmp"/b?? |xargs -P "${JOBS:-4}" -n1 bash -ec '
      set -o pipefail
      "$tmp/dense" 35 <"$0" 2>"$0.log" | "$tmp/denseCanon" >"$0.rep"'
    awk '$1==35{a+=$2;b+=$3;c+=$4}END{print a,b,c}' "$tmp"/b??.log
    sort -u "$tmp"/b??.rep >"$tmp/all"
    wc -l "$tmp/all"
    g++ -std=c++17 -O3 -march=native -DFASTHEADS -DEIGHT35 corner8.cpp -o "$tmp/pair"
    python3 -B corner8.py eight35 >"$tmp/corner"
    split -n l/32 "$tmp/all" "$tmp/ch"
    printf '%s\n' "$tmp"/ch?? | xargs -P "${JOBS:-4}" -n1 bash -ec '
      "$tmp/pair" "$tmp/corner" 2000 <"$0" >"$0.pass" 2>"$0.log"'
    cat "$tmp"/ch??.pass >"$tmp/pass"
    wc -l "$tmp/pass"
    cmp pairedEight35.txt "$tmp/pass"
    (cd "$tmp"; sha256sum -c "$dir/eight35.sha256")
    ;;
  *) exit 2 ;;
esac
for p in pack36 checkPack36;do
  g++ -std=c++17 -O3 -march=native -DROW_GOAL=16 -DRESIDUAL_EDGES=35 "$p.cpp" -o "$tmp/$p"
done
"$tmp/pack36" "$tmp/wit" <"$tmp/pass" >"$tmp/packed"
"$tmp/checkPack36" "$tmp/wit" <"$tmp/pass" >"$tmp/checked"
cmp "$tmp/packed" "$tmp/checked"
test ! -s "$tmp/packed"
