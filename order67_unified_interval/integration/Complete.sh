#!/usr/bin/env bash
# Replay the paired signs and both terminal partner layers.
set -euo pipefail
unset PYTHONOPTIMIZE
mode=${1:---all}
work=${2:-$(mktemp -d)}
sha256sum --quiet -c TerminalInputs.sha256
bash Complete33.sh "$mode" "$work"
if [[ $mode == --all ]]; then
    (cd ../simultaneous_selection/transition
     python3 -B Layer.py
     python3 -B Complete.py
     python3 -B Bridge.py
     python3 -B Omit.py
     python3 -B Normal.py)
    (cd ../active_contacts
     python3 -B partners.py
     python3 -B joint_partners.py)
fi
if [[ $mode != --cached ]]; then
    z=../simultaneous_selection/transition
    python3 -B "$z/Scope.py" "$work/final.jsonl" "$work/pre.jsonl"
    python3 -B "$z/Extract.py" "$work/pre.jsonl"
fi
lean Terminal.lean
lean Omission.lean
python3 -B OmitAudit.py
python3 -B NormalAudit.py
python3 -B BridgeJoin.py
python3 -B Terminal.py "$work" "$mode"
lean TwoEnds.lean
python3 -B TwoEnds.py
