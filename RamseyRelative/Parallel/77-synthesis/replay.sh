#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
mode=${1:---controls}
case "$mode" in
    --controls|--std) ;;
    --price|--all) math=$(cd "${2:?supply a prepared mathlib checkout}" && pwd) ;;
    *) echo 'Use --controls, --std, --price MATHLIB or --all MATHLIB' >&2; exit 2 ;;
esac
python3 -B "$here/stage.py" "$work/tree"
par="$work/tree/RamseyRelative/Parallel"
(
    cd "$work/tree/RamseyRelative/Parallel"
    for f in 61-critical/check.mjs 62-component/check.js 64-thick/check.mjs 65-six/check.js \
             67-crossing/check_sites.js 68-thirteen/check.cjs 69-return/check.cjs; do
        echo "=== $f"
        node "$f"
    done
    python3 -B - <<'PY'
for k, expected in [(2,14),(4,49),(8,141),(16,367)]:
    weights = [i.bit_count() for i in range(k)]
    raw = k+1+sum(min(9*w+6,10*w+3,11*w) for w in weights)
    closed = k+1+sum(11*w-2*max(0,w-3) for w in weights)
    if raw != closed or closed != expected:
        raise ValueError(k)
    print('component contact floor', k, closed)
PY
) | tee "$work/controls"
diff -u "$here/Controls.txt" "$work/controls"
if [[ $mode == --std || $mode == --all ]]; then
    python3 -B "$here/standard.py" "$par"
fi
if [[ $mode == --price || $mode == --all ]]; then
    python3 -B "$here/price.py" "$par" "$math"
fi
