#!/usr/bin/env bash
# Run from any directory. No files under older snapshots are rewritten.
set -euo pipefail
unset PYTHONOPTIMIZE
export LC_ALL=C PYTHONDONTWRITEBYTECODE=1
cd "$(dirname "$0")"
here=$PWD
root=$(cd ../.. && pwd)
mode=${1:---full}
case $mode in --quick|--full) ;; *) echo 'Usage: bash Replay.sh [--full|--quick] [v3-layer-directory]' >&2; exit 2 ;; esac
sha256sum --quiet -c Inputs.sha256
sha256sum --quiet -c Outputs.sha256
out=$(mktemp -d "$here/check.XXXXXX")
trap 'rm -rf "$out"' EXIT
export TMPDIR=$out
prior=order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/prior/Order67G11Verify.py
if [[ ! -f "$root/../$prior" ]]; then
    # A sparse worktree may omit this transitive import of Pairs.py.
    git show "124095dc99a4bf61074b1d602e31d0ffe993d799:$prior" > "$out/Order67G11Verify.py"
    export PYTHONPATH="$out${PYTHONPATH:+:$PYTHONPATH}"
fi
(
    cd "$root"
    if [[ $mode == --full ]]; then
        bash hall/edge111/Saturation/Replay.sh "$root"
        python3 -B "$here/Guard.py"
        g++ -O3 -std=c++17 "$here/OneBare.cpp" -o "$out/one"
        "$out/one" > "$out/one.txt"
        diff -u <(tail -4 "$here/OneBare.md" | sed 's/^    //') "$out/one.txt"
    else
        echo 'Using the imported one-bare census. Use --full for the upstream restoration search.'
    fi
    python3 hall/edge111/Verify.py > "$out/ref111"
    cmp hall/edge111/Replay.txt "$out/ref111"
    python3 -B hall/edge111/Impact.py integration/round3/v3/Hist42.csv.gz > "$out/impact"
    cmp hall/edge111/Impact.txt "$out/impact"
    python3 -B hall/edge110/Check110.py . "$out/Survivors.csv" > "$out/ref110"
    cmp hall/edge110/Replay.txt "$out/ref110"
    cmp hall/edge110/Survivors.csv "$out/Survivors.csv"
)
python3 -B Pruning.py
bash Specialists.sh "$mode" "$out"
python3 -B Saturation.py > "$out/Saturation.txt"
python3 -B Local111.py > "$out/Local111.csv"
python3 -B Prices110.py > "$out/Prices110.txt"
g++ -std=c++17 -O3 ../../hall/edge110/Weights110.cpp -o "$out/ref"
g++ -std=c++17 -O3 Recursion110.cpp -o "$out/independent"
for B in 2 3; do
    for total in "$((105-2*B))" "$((109-2*B))"; do
        "$out/ref" "$B" "$total" > "$out/ref.$B"
        "$out/independent" "$B" "$total" > "$out/weights"
        cmp "$out/ref.$B" "$out/weights"
        if [[ $total == "$((105-2*B))" ]]; then cp "$out/weights" "$out/p$B"; else cp "$out/weights" "$out/w$B"; fi
    done
done
python3 -B Audit110.py "$out" "$out/independent.csv"
python3 -B Projection.py "$out"
python3 -B Transfer25.py "$out"
args=()
if [[ $# -ge 2 ]]; then args=(--layers "$2"); fi
python3 -B Reprice.py "$out" "${args[@]}"
python3 -B Join.py "$out"
python3 -B Confirm.py "$out"
mkdir -p "$out/transfer"
gzip -dc "$out/Reduced.csv.gz" > "$out/transfer/Joint3.csv"
python3 -B ../round3/v3/Pairs.py "$out"
gzip -dc ../round3/v3/Paired3.csv.gz | cmp - "$out/transfer/Paired3.csv"
cmp ../round3/v3/Signed3.csv "$out/transfer/Signed3.csv"
if command -v lean >/dev/null; then
    lean Arithmetic.lean
else
    echo 'Lean unavailable. Run lean Arithmetic.lean separately with 4.33.1.'
fi
while read -r digest f; do
    if [[ $f == *.gz ]]; then
        cmp <(gzip -dc "$f") <(gzip -dc "$out/$f")
    else
        cmp "$f" "$out/$f"
    fi
done < Outputs.sha256
echo "Round four $mode replay agrees with all frozen outputs."
