#!/usr/bin/env bash
# From order67_unified_interval/integration, with Lean on PATH.
set -euo pipefail
unset PYTHONOPTIMIZE
mode=${1:---all}
work=${2:-$(mktemp -d)}
sha256sum --quiet -c PairInputs.sha256
bash RoundTwo.sh "$mode" "$work"
if [[ $mode == --all ]]; then
    (cd ../simultaneous_selection/transition
     python3 -B Replay.py
     python3 -B Population16.py)
fi
lean Pair33.lean
python3 -B Pair33.py "$work"
