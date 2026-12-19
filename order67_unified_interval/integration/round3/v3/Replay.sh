#!/usr/bin/env bash
set -euo pipefail
unset PYTHONOPTIMIZE
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
mode=${1:---full}
work=${2:-$(mktemp -d)}
mkdir -p "$work"
work=$(cd "$work" && pwd)
[[ "$work" != "$PWD" ]]
sha256sum --quiet -c Inputs.sha256
sha256sum --quiet -c Outputs.sha256
(cd ..; sha256sum --quiet -c Inputs.sha256)
(cd ../v1; sha256sum --quiet -c Outputs.sha256)
(cd ../v2; sha256sum --quiet -c Inputs.sha256; sha256sum --quiet -c Outputs.sha256)
case $mode in
    --full)
        bash ../v2/Replay.sh --full "$work"
        bash ../../../critical_transfer/round3/replay.sh
        bash ../../../active_contacts/round3/Replay.sh
        if [[ -f ../../../simultaneous_selection/round3/Replay.sh ]] && sha256sum --quiet -c Agent5.sha256; then
            cmp RouteInput.csv.gz ../../../simultaneous_selection/round3/Survivors.csv.gz
            cmp SupportInput.csv.gz ../../../simultaneous_selection/round3/Supports.csv.gz
            if command -v lean >/dev/null; then sh ../../../simultaneous_selection/round3/Replay.sh; fi
        else
            echo 'Using pinned Agent 5 tables and the imported Stars theorem.'
        fi
        bash ../../../inactive_recurrence/round3/replay.sh --layers "$work"
        ;;
    --cached) test -f "$work/hall.cpp" || { echo 'Supply the full search directory as argument 2.' >&2; exit 2; } ;;
    *) echo 'Usage: bash Replay.sh [--full|--cached] [work-directory]' >&2; exit 2;;
esac
if command -v lean >/dev/null; then
    lean ../../../critical_transfer/round3/Cap.lean
    lean ../../../inactive_recurrence/round3/Pure42.lean
    lean ../../../inactive_recurrence/round3/Cut42.lean
    lean ../../../active_contacts/round3/Bounds.lean
    lean Slack.lean
else
    echo 'Lean unavailable, skipping arithmetic proofs'
fi
python3 -B Transfer.py "$work"
python3 -B Lift.py "$work"
python3 -B Pairs.py "$work"
for f in Joint3 Hist42 Paired3; do gzip -dc "$f.csv.gz" | cmp - "$work/transfer/$f.csv"; done
for f in Excluded.csv Groups3.csv Counts3.csv Bounds.csv Diameter.csv Exact42.csv Signed3.csv; do cmp "$f" "$work/transfer/$f"; done
echo 'All v3 outputs agree.'
