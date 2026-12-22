#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
python3 -B check.py
python3 -B sender.py
if [[ ${1:-} != --historical ]]; then exit 0; fi
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
(
  cd ../../order67_exclude44
  bash replayPrivate44.sh
  bash replayFinish44.sh
  for name in tenSet tenWalk fortyOne fortyTwo; do
    g++ -std=c++17 -O3 "$name.cpp" -o "$scratch/$name"
    "$scratch/$name" | cmp - "$name.txt"
  done
)
(
  cd ../../order67_exchange45
  # Run the finite tests separately from the Lean build.
  sed '/^lean Order67Exchange.lean$/d' replay.sh | bash -s -- --reuse-eleven
)
