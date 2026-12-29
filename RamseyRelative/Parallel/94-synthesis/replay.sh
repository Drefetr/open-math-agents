#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
if [[ $# != 0 && ( $# != 2 || $1 != --lean ) ]]; then
    echo "usage: $0 [--lean /path/to/prepared/mathlib]" >&2
    exit 2
fi
export PYTHONHASHSEED=0 LC_ALL=C
unset PYTHONOPTIMIZE
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 -B "$here/stage.py" "$work/tree" >"$work/stage"
tail -n17 "$work/stage" | diff -u "$here/Stage.txt" -
p=$work/tree/RamseyRelative/Parallel
(
    cd "$p"
    for f in 7[89]-*/*.py 8?-*/*.py 9[0-3]-*/*.py; do
        echo "== $f"
        python3 -B "$f"
    done
    echo "== 91-redirect/audit91.py --full"
    python3 -B 91-redirect/audit91.py --full
    echo "== 94-synthesis/check.py"
    python3 -B "$here/check.py" "$p"
) | tee "$work/controls"
diff -u "$here/Controls.txt" "$work/controls"
if [[ $# == 2 ]]; then
    python3 -B "$here/lean.py" "$p" "$2" 2>&1 | tee "$work/lean"
    diff -u "$here/Lean.txt" "$work/lean"
fi
