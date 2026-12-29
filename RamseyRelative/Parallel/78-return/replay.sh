#!/usr/bin/env bash
# Run inside 'lake env' for the pinned mathlib. Keep all outputs temporary.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=2
cd "$out"
lean --version
for m in Return Ordered Pair PairCount Local Pack; do
  cp "$src/$m.lean" .
  lean -j2 -o "$m.olean" "$m.lean"
  leanchecker -v "$m"
done
