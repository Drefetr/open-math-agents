#!/usr/bin/env bash
# Called by verify44.sh with the verified forced-set list and cuts executable.
set -euo pipefail
cd "$(dirname "$0")"
export tmp=$1
python3 -B leaves.py "$tmp" first10.txt >"$tmp/leaves.txt"
cmp leaves.txt "$tmp/leaves.txt"
seq 0 5 | xargs -P "${JOBS:-4}" -n1 bash -c '
  python3 -B leaflink.py "$0" "$tmp/forced" >"$tmp/leaf$0"
'
cat "$tmp"/leaf[0-5] | LC_ALL=C sort >"$tmp/results"
awk '{print $1,$2,"excluded"}' leaves.txt | LC_ALL=C sort | cmp - "$tmp/results"
wc -l "$tmp/results"
cmp leaf-results.txt "$tmp/results"
