#!/usr/bin/env bash
# Run from this directory with an absolute temporary folder as argument two.
set -euo pipefail
mode=$1
out=$2
export PYTHONDONTWRITEBYTECODE=1 TMPDIR="$out"
hall=$PWD/../../hall/edge110/round4
(
    cd "$hall/four_bare"
    # Run the upstream script from its own source directory. Only relocate
    # mktemp to respect ownership of concurrent specialist folders.
    sed -e '/^cd /d' -e 's|"$PWD/.check|"$TMPDIR/.check|' replay.sh > "$out/four.sh"
    if [[ $mode == --full ]]; then
        SPLIT=1 bash "$out/four.sh"
        bash "$out/four.sh" audit
    else
        bash "$out/four.sh" quick
    fi
    if command -v lean >/dev/null; then lean Four.lean; fi
)
if [[ $mode == --full ]]; then
    python3 -B "$hall/pure/Replay.py" --jobs "${JOBS:-4}"
else
    python3 -B "$hall/pure/Exchange.py"
    python3 -B "$hall/pure/Transfer.py"
fi
if command -v lean >/dev/null; then lean "$hall/pure/Arithmetic.lean"; fi
