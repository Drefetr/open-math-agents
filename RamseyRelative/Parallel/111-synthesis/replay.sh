#!/usr/bin/env bash
# Run with a fresh output directory and (optionally) a clean pinned mathlib checkout.
set -euo pipefail
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 LEAN_NUM_THREADS=2
unset LEAN_PATH PYTHONOPTIMIZE
s=$(cd "$(dirname "$0")" && pwd -P)
repo=$(git -C "$s" rev-parse --show-toplevel)
work=$(realpath -m "$1")
mkdir "$work"
root="$work/input"
par="$root/RamseyRelative/Parallel"
python3 -B "$s/stage.py" "$root" >"$work/stage.log"
tail -17 "$work/stage.log" | diff -u "$s/Stage.txt" -
bash "$s/controls.sh" "$par" >"$work/controls.log"
diff -u "$s/Controls.txt" "$work/controls.log"
bash "$s/additional.sh" "$par" >"$work/extra.log"
diff -u "$s/Additional.txt" "$work/extra.log"
echo "PASS staging and controls"
if (( $# < 2 )); then exit 0; fi
gitdir=$(git -C "$repo" rev-parse --absolute-git-dir)
python3 -B "$s/lean.py" "$par" >"$work/all.log"
diff -u "$s/Lean.txt" "$work/all.log"
GIT_DIR="$gitdir" python3 -B "$par/107-balanced/replay.py" --staged "$root" >"$work/107.log"
diff -u "$s/Balanced.txt" "$work/107.log"
python3 -B "$par/109-restore/replay.py" "$par" "$2" >"$work/109.log"
diff -u "$par/109-restore/Lean.txt" "$work/109.log"
GIT_DIR="$gitdir" python3 -B "$par/110-prepared/replay.py" >"$work/110.log"
diff -u "$par/110-prepared/Replay.txt" "$work/110.log"
echo "PASS all Lean groups"
