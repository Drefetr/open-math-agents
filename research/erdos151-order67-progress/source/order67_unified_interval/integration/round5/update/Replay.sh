#!/usr/bin/env bash
# All generated files stay outside Git.
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C OPENBLAS_NUM_THREADS=1
cd "$(dirname "$0")"
test "$#" -le 1
case ${1:-} in --sources|'') ;; *) echo 'Use bash Replay.sh [--sources]' >&2; exit 2 ;; esac
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export TMPDIR=$out
sha256sum --quiet -c Inputs.sha256
(cd .. && sha256sum --quiet -c Inputs.sha256 && sha256sum --quiet -c Outputs.sha256)
jobs=()
start_check(){
    local label=$1
    shift
    "$@" >"$out/$label.log" 2>&1 &
    jobs+=("$!/$label")
}
finish_checks(){
    local pair failed=0
    for pair in "${jobs[@]}"; do
        if wait "${pair%/*}"; then
            echo "Verified ${pair#*/}"
        else
            cat "$out/${pair#*/}.log"
            failed=1
        fi
    done
    jobs=()
    test "$failed" = 0
}
if [[ ${1:-} == --sources ]]; then
    # The old inventory is frozen and has no registered imports. Its
    # quarantine notice is expected. This update performs a separate join.
    pushd ../../.. >/dev/null
    start_check baseline bash integration/round5/Replay.sh
    start_check source1 bash simultaneous_selection/round5/Replay.sh
    start_check source2 bash inactive_recurrence/round5/replay.sh
    start_check source3 python3 -B hall/edge110/round5/one_inactive/Verify.py
    start_check source4 bash critical_transfer/round5/replay.sh
    start_check source5 python3 -B active_contacts/round5/Check.py
    finish_checks
    python3 -B active_contacts/round5/Single.py
    for p in Greedy Concurrent Example Overlap; do
        python3 -B "simultaneous_selection/round5/$p.py"
    done
    popd >/dev/null
fi
mkdir "$out/alt"
start_check A1 python3 -B A1.py
start_check A2 python3 -B A2.py --export "$out/alt/Placement.csv" --full "$out/Full.csv"
start_check A3 python3 -B A3.py
start_check A4 python3 -B A4.py
start_check A5 python3 -B A5.py
start_check refine python3 -B Refine.py "$out"
finish_checks
cmp "$out/alt/Placement.csv" "$out/Placement.csv"
python3 -B Integrate.py "$out"
start_check independent python3 -B Alternate.py "$out"
start_check signed python3 -B Routes.py "$out"
start_check records python3 -B Cross.py "$out/Decisions.csv.gz"
start_check original python3 -B Original.py "$out"
finish_checks
sha256sum --quiet -c Outputs.sha256
while read -r digest file; do
    case $file in
        *.gz) cmp <(gzip -dc "$file") <(gzip -dc "$out/$file") ;;
        *) cmp "$file" "$out/$file" ;;
    esac
done < Outputs.sha256
echo 'All five audits, joint refinements, signed routes and predecessor checks passed.'
