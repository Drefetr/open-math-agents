#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
export GENG=${GENG:-geng}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lean Order67Rank23.lean
(
 cd ../order67_exchange45
 bash replay.sh --reuse-eleven
 python3 inputs.py "$tmp"
 g++ -O3 -std=c++17 ../order67_exclude45/scan.cpp -o "$tmp/scan"
 python3 ten.py "$tmp/scan" "$tmp/ten" "$tmp/b2"
 python3 caps.py
)
g++ -O3 -std=c++17 cuts.cpp -o "$tmp/cuts"
split -d -n l/8 "$tmp/eleven" "$tmp/batch"
export tmp
printf '%s\n' "$tmp"/batch* | xargs -P "${JOBS:-4}" -n1 bash -c '
 set -eu
 "$tmp/scan" 11 force 50000 < "$1" > "$tmp/out${1##*/}"
' _
cat "$tmp"/outbatch* > "$tmp/forced"
echo "2fe09dcb7aa609a1ef68c32f2564feb73d72a61d65ed041ebe933bd5c3e6c439  $tmp/forced" | sha256sum -c -
python3 proof.py "$tmp" | tee "$tmp/manifest"
cmp manifest.txt "$tmp/manifest"
bash checkleaves.sh "$tmp"
