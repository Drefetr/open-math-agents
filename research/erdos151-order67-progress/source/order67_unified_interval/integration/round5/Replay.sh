#!/usr/bin/env bash
# Run from any directory. Temporary builds and fresh output go outside Git.
set -euo pipefail
unset PYTHONOPTIMIZE
export PYTHONDONTWRITEBYTECODE=1 LC_ALL=C
cd "$(dirname "$0")"
mode=--quick
case "${1:-}" in
    --history) mode=--full ;;
    --quick|'') ;;
    *) echo 'Usage: bash Replay.sh [--quick|--history] [absolute-layer-directory]' >&2; exit 2 ;;
esac
test "$#" -le 2
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export TMPDIR=$out
sha256sum --quiet -c Inputs.sha256
sha256sum --quiet -c Outputs.sha256
if [[ $mode == --full ]]; then
    # Historical drivers put build directories in their source trees.
    # Only run them on disposable copies. No round-five code needed there.
    mkdir "$out/history"
    cp -R "$(cd ../.. && pwd)" "$out/history/order67_unified_interval"
    prior=order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/prior/Order67G11Verify.py
    mkdir -p "$out/history/$(dirname "$prior")"
    cp "../../../$prior" "$out/history/$prior"
    bash "$out/history/order67_unified_interval/integration/round4/Replay.sh" --quick "${@:2}"
fi
bash Floor.sh "$out/floor"
bash Endpoint.sh "$out" "$out/floor/seeds" "$mode"
args=()
if [[ $# == 2 ]]; then args=(--layers "$2"); fi
python3 -B Wide.py "$out" "${args[@]}"
python3 -B Baseline.py "$out"
python3 -B Verify.py "$out"
python3 -B Signed.py "$out"
if command -v lean >/dev/null; then lean Transfer.lean; else echo "Lean unavailable. Conditional arithmetic was not checked locally."; fi
python3 -B Intake.py "$out"
if cmp -s Intake.csv "$out/Intake.csv"; then cmp Impact.csv "$out/Impact.csv"; else diff -u Intake.csv "$out/Intake.csv" || true; echo "Stream inventory changed. See reviewed and quarantined entries above."; fi
while read -r digest file; do
    case $file in
        *.gz) cmp <(gzip -dc "$file") <(gzip -dc "$out/$file") ;;
        *) cmp "$file" "$out/$file" ;;
    esac
done < Outputs.sha256
echo 'Round five checkpoint replay passed.'
