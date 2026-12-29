#!/usr/bin/env bash
# Run from any directory in the checkout after fetching the pinned 11 commit.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
rr=$(cd "$src/../.." && pwd)
pin=ec9b64e9a31d416ab6b52807d5f125047a6f5e44
mode=${1:-native}
case "$mode" in
  native|negative) ;;
  wasm34|wasm33) assets=$(cd "${2:?supply compiler asset checkout}" && pwd) ;;
  *) echo "Expected native, negative, wasm34 or wasm33" >&2; exit 2 ;;
esac
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
cp "$rr"/{DegreeThree/Candidates,Components/Capacity}.lean .
for f in Capacity.patch FiniteCount.lean SevenSites.lean Obstruction.lean wasm.py wasm33.cjs; do
    git -C "$src" show "$pin:RamseyRelative/Parallel/11-lean/$f" > "$f"
done
echo "Pinned inputs from the synthesis and $pin"
sha256sum --check --strict "$src/Inputs.sha256"
cat "$src/Inputs.sha256"
export LEAN_PATH="$build"
case "$mode" in
  native|negative)
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
    version=$(lean --version)
    echo "$version"
    [[ $version == *'version 4.33.1,'* ]]
    ;;
  wasm34|wasm33)
    python3 wasm.py "prepare${mode#wasm}" "$assets"
    python3 wasm.py --version > version.log 2>&1 || true
    if [[ $mode == wasm34 ]]; then
        grep -F 'Lean (version 4.34.1,' version.log
        sed -i '1s/^import Std$/import Init/' Candidates.lean
    else
        grep -F 'Lean (version 4.33.0-pre,' version.log
    fi
    ;;
esac

# Independent run, no patched files or proof modules in the control.
if [[ $mode == negative ]]; then
    lean -o Candidates.olean Candidates.lean
    mv Capacity.lean Original.lean
    if lean -o Original.olean Original.lean > Original.log 2>&1; then
        echo "Unexpected success on unpatched Capacity" >&2
        exit 1
    fi
    echo "Primary diagnostics from unpatched Capacity"
    grep -F 'Original.lean:31:2: error: Too many variable names provided at alternative `edge`' Original.log
    grep -F 'Original.lean:39:2: error: Too many variable names provided at alternative `step`' Original.log
    echo "EXPECTED FAILURE unpatched Capacity"
    exit 0
fi

patch --batch --fuzz=0 Capacity.lean < Capacity.patch
own=(Join Rank Masks Criterion Shore Variants Star Audit)
for m in "${own[@]}"; do cp "$src/$m.lean" .; done
modules=(Candidates Capacity FiniteCount SevenSites Obstruction "${own[@]}")
echo "Staged SHA-256"
sha256sum "${modules[@]/%/.lean}"
if grep -Enw 'sorry|admit|axiom|native_decide' "${modules[@]/%/.lean}"; then exit 1; fi
if [[ $mode == wasm33 ]]; then
    # This runner imports only exported names. Keep Std, concatenate in order.
    {
        cat Candidates.lean
        for m in "${modules[@]:1}"; do sed '/^import /d' "$m.lean"; done
    } > Full.lean
    sha256sum Full.lean
    modules=(Full)
fi

compile() {
    local m=$1
    case "$mode" in
        native) lean -o "$m.olean" "$m.lean" ;;
        wasm34) python3 wasm.py -o "/src/$m.olean" "/src/$m.lean" ;;
        wasm33) python3 wasm.py -R /work -o "/work/$m.olean" "/work/$m.lean" ;;
    esac
}

for m in "${modules[@]}"; do
    echo "Checking $m"
    if ! compile "$m" > "$m.log" 2>&1; then cat "$m.log" >&2; exit 1; fi
    test -s "$m.olean"
    if grep -E 'sorryAx|declaration uses .sorry.|: error[:(]' "$m.log"; then exit 1; fi
    if [[ $m == Full ]]; then
        grep -F 'Reporting complete, hasErrors = false' "$m.log"
        sed -n "/^'_private.Full.0.Erdos151.RamseyRelative.DegreeThree.root_repair'/,\$p" "$m.log" |
            grep -v '^\[DEBUG:'
    else
        cat "$m.log"
    fi
    echo "PASS $m"
done
python3 - "$m.log" <<'PY'
from pathlib import Path
import re
import sys

audit = Path('Audit.lean').read_text()
expected = re.findall(r'^#print axioms (\S+)', audit, re.M)
checks = re.findall(r'^#check (\S+)', audit, re.M)
if len(set(expected)) != 32 or expected != checks:
    sys.exit('incomplete audit source')
log = Path(sys.argv[1]).read_text()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name in expected:
    key = "Erdos151.RamseyRelative.Repair." + name + "'"
    results = re.findall(re.escape(key) + r' (does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])', log)
    if len(results) != 1:
        sys.exit('missing or duplicated axiom report for ' + name)
    axioms = {s.strip() for s in results[0][1].split(',') if s.strip()}
    if axioms - allowed:
        sys.exit('unexpected axiom for ' + name)
print('PASS', len(expected), 'signature and axiom checks')
PY
if [[ $mode == native ]]; then
    checker="$(lean --print-prefix)/bin/leanchecker"
    "$checker" -v "${modules[@]}"
    echo "PASS kernel replay of ${#modules[@]} modules"
    if [[ ${FRESH:-0} == 1 ]]; then
        "$checker" -v --fresh Audit
        echo "PASS fresh kernel replay of Audit with imports"
    fi
fi
echo "PASS $mode"
