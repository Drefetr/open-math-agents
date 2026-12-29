#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
ulimit -v 1048576
timeout 30s python3 -B generate13.py > "$tmp/hits"
cmp Hits13.txt "$tmp/hits"
timeout 30s python3 -B check.py > "$tmp/controls"
diff -u Controls.txt "$tmp/controls"
cat "$tmp/controls"
bash ../48-synthesis/projection.sh
