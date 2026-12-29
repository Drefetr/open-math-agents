#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
base=$here/../94-synthesis
if [[ $# -ne 1 ]]; then
    echo "usage: bash $0 /path/to/clean/mathlib" >&2
    exit 2
fi
export PYTHONHASHSEED=0 LC_ALL=C
unset PYTHONOPTIMIZE LEAN_PATH
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
python3 -B "$base/stage.py" "$tmp/input" > "$tmp/stage"
tail -n17 "$tmp/stage" | diff -u "$base/Stage.txt" -
par=$tmp/input/RamseyRelative/Parallel
python3 -B "$here/control.py" "$par/93-twostep/Shared93.lean" | tee "$tmp/controls"
diff -u "$here/Controls.txt" "$tmp/controls"
python3 -B "$here/replay.py" "$par" "$1" 2>&1 | tee "$tmp/lean"
diff -u "$here/Lean.txt" "$tmp/lean"
