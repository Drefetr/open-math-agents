#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONHASHSEED=0 PYTHONDONTWRITEBYTECODE=1
p=$(cd "$1" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
check() {
  local f=$1
  diff -u "$f" "$tmp/log"
  echo "MATCH ${PWD##*/}/$f"
  sha256sum < "$tmp/log"
}
run() (ulimit -t 120 -v 1048576; timeout 180s python3 -B "$@")
cd "$p/46-referee"
timeout 600 python3 -B replay.py "$p" > "$tmp/log"
check Checks.txt
run make_boundary.py > "$tmp/log"
check boundary.json
run insertion_checks.py > "$tmp/log"
check InsertionChecks.txt
cd "$p/45-search"
timeout 720 bash replay.sh > "$tmp/log"
check Replay.txt
tail -3 "$tmp/log"
cd "$p/38-exchange"
run verify.py > "$tmp/log"
check Replay.txt
run Links/check.py
run Links/weak_labels.py
cd "$p/39-separator"
run check_balanced.py
cd "$p/41-third"
{ run verify.py Projection.json; run controls.py; } > "$tmp/log"
check Checks.txt
run produce.py > "$tmp/log"
check Projection.json
cd "$p/42-resistance"
run check.py > "$tmp/log"
check Checks.txt
cd "$p/43-layers"
run check.py > "$tmp/log"
check Check.txt
cd "$p/44-links"
run verify.py
run check.py > "$tmp/log"
check Checks.txt
run check.py --rows > "$tmp/log"
check Rows.txt
