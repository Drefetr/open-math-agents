#!/usr/bin/env bash
# Point LEAN_PATH at the compiled Mathlib and its dependencies.
set -euo pipefail
cd "$(dirname "$0")/.."
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
lean --version
files=(Order67BareEdges Order67G11Lower{Links,Exchange,Incoming,Reverse,Allocation,Tail,Nine,Dual,Pure,Cross,Terminal,Drop,OddLink,Twelve})
for name in "${files[@]}"; do
    sha256sum "$name.lean"
    lean -j1 -s65536 -o "$build/$name.olean" "$name.lean" > "$build/out" 2>&1 || { cat "$build/out"; exit 1; }
    cat "$build/out"
    if grep -q 'sorryAx' "$build/out" || grep 'depends on axioms:' "$build/out" | grep -qvE 'depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]$'; then exit 1; fi
    if [[ $name != Order67BareEdges ]]; then
        grep -qE 'depends on axioms|does not depend on any axioms' "$build/out"
    fi
done
echo 'PASS 14 lower-frontier modules'
