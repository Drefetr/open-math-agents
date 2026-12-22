#!/usr/bin/env bash
# The short default checks the table chain. Explicitly opt in to expensive local proofs.
set -euo pipefail
unset PYTHONOPTIMIZE
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1 PYTHONUNBUFFERED=1
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
accounting() {
    python3 -B Verify.py | tee "$tmp/results"
    cmp Results.txt "$tmp/results"
}
case "${1:-tables}" in
    tables) accounting; exit 0 ;;
    lower|34|35|36|37|38|39|40|all) mode=$1 ;;
    *) echo "usage: bash Replay.sh [tables|lower|34|35|36|37|38|39|40|all]" >&2; exit 2 ;;
esac
links=()
matched=()
if [[ -n ${LINKS:-} ]]; then
    [[ $LINKS = /* ]] || { echo 'LINKS must be absolute' >&2; exit 2; }
    export LINKS
    links=("$LINKS")
fi
if [[ -n ${MATCHED:-} ]]; then
    [[ $MATCHED = /* ]] || { echo 'MATCHED must be absolute' >&2; exit 2; }
    matched=("$MATCHED")
fi
run() (
    echo "Replaying $1"
    cd ../by_high
    case "$1" in
        lower)
            cd ../../order67_lower33
            sha256sum --quiet -c SHA256SUMS
            sub=Order67Lower32/Order67Excess16
            python3 -B "$sub/Order67Lower30/Verify.py"
            python3 -B "$sub/Check16.py"
            python3 -B Order67Lower32/Check32.py
            python3 -B Check33.py ;;
        34|37) bash "H$1/replay.sh" ;;
        35) python3 -B H35/Check.py ;;
        36|39) bash "H$1/replay.sh" "${links[@]}" ;;
        38)
            python3 -B H38/Check.py
            python3 -B H38/overlap/Replay.py "${links[@]}"
            python3 -B H38/spanning/Replay.py "${links[@]}" ;;
        40) bash H40/replay.sh "${matched[@]}" ;;
    esac
)
if [[ $mode = all ]]; then
    # H34 already invokes H35/Check.py.
    for stage in lower 34 36 37 38 39 40; do run "$stage"; done
    accounting
else
    run "$mode"
fi
