#!/usr/bin/env bash
# Usage at repository root: bash RamseyRelative/Parallel/11-lean/replay.sh
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mode=${1:-native}
if [[ $mode != native ]]; then
    assets=$(cd "${2:?supply the pinned WASM checkout as argument 2}" && pwd)
fi
build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
cp "$src"/../../{DegreeThree/Candidates,Components/Capacity,Bipartite/Exchange,Private/Pivot}.lean .
cp "$src"/{FiniteCount,SevenSites,Obstruction,LowerTrace,Deletion,Audit}.lean .
cp "$src/Capacity.patch" .
echo "Input SHA-256"
sha256sum Candidates.lean Capacity.lean Exchange.lean Pivot.lean Capacity.patch
cp Capacity.lean Original.lean
patch --batch --fuzz=0 Capacity.lean < Capacity.patch
modules=(Candidates Capacity Exchange Pivot FiniteCount SevenSites Obstruction LowerTrace Deletion Audit)

case "$mode" in
  native)
    export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
    export LEAN_PATH="$build"
    version=$(lean --version)
    echo "$version"
    [[ $version == *'version 4.33.1,'* ]] || exit 1
    compiler=(lean)
    ;;
  wasm34|wasm33)
    python3 "$src/wasm.py" "prepare${mode#wasm}" "$assets"
    compiler=(python3 "$src/wasm.py")
    # Some WASM CLIs exit nonzero after printing a valid version.
    "${compiler[@]}" --version >version.log 2>&1 || true
    if [[ $mode == wasm34 ]]; then
      grep -F 'Lean (version 4.34.1,' version.log || { cat version.log >&2; exit 1; }
      sed -i '1s/^import Std$/import Init/' Candidates.lean
    else
      grep -F 'Lean (version 4.33.0-pre,' version.log || { cat version.log >&2; exit 1; }
    fi
    ;;
  *) echo "Unknown mode: $mode" >&2; exit 2 ;;
esac

compile() {
    local m=$1
    case "$mode" in
      native) "${compiler[@]}" -o "$m.olean" "$m.lean" ;;
      wasm34) "${compiler[@]}" -o "/src/$m.olean" "/src/$m.lean" ;;
      wasm33) "${compiler[@]}" -R /work -o "/work/$m.olean" "/work/$m.lean" ;;
    esac
}

echo "Staged SHA-256"
sha256sum "${modules[@]/%/.lean}"
if [[ $mode == wasm33 ]]; then
    # The browser compiler imports only exported declarations. Combining the
    # sources avoids changing visibility and retains the original import Std.
    {
        cat Candidates.lean
        for m in "${modules[@]:1}"; do sed '/^import /d' "$m.lean"; done
    } > Full.lean
    sha256sum Full.lean
    modules=(Full)
fi

for m in "${modules[@]}"; do
    echo "Checking $m"
    if ! compile "$m" >"$m.log" 2>&1; then
        cat "$m.log" >&2
        exit 1
    fi
    test -s "$m.olean"
    if grep -E 'sorryAx|declaration uses .sorry.|^.*: error[:(]' "$m.log"; then exit 1; fi
    if [[ $m == Full ]]; then
        grep -F 'Reporting complete, hasErrors = false' "$m.log"
        sed -n "/^'_private.Full.0.Erdos151.RamseyRelative.DegreeThree.root_repair'/,\$p" "$m.log" |
            grep -v '^\[DEBUG:'
    else
        cat "$m.log"
    fi
    echo "PASS $m"
    if [[ $m == Candidates ]]; then
        if compile Original >Original.log 2>&1; then
            echo "Upstream Capacity compiled unchanged"
        else
            echo "Unpatched Capacity diagnostics (separate negative control)"
            grep -F 'Too many variable names' Original.log | grep -F 'edge'
            grep -F 'Too many variable names' Original.log | grep -F 'step'
        fi
    fi
done
test "$(grep -c '^#print axioms ' Audit.lean)" -eq 45
test "$(grep -Ec 'depends on axioms|does not depend on any axioms' "$m.log")" -ge 45
echo "PASS $mode"
