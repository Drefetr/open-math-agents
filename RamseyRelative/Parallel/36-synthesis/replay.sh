#!/usr/bin/env bash
# Run the pinned controls in an isolated overlay. No certificates are rewritten.
set -euo pipefail
P=$(cd "$1" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
export PYTHONHASHSEED=0
unset PYTHONOPTIMIZE
verify() {
    local name=${1:-Checks.txt}
    diff -u "$name" "$tmp/log"
    echo "MATCH $(basename "$PWD")/$name $(sha256sum < "$tmp/log" | cut -c1-64)"
}
cd "$P/34-referee"
for file in matching.py debt.py host.py rows.py; do
  echo "python3 -B $file"
  python3 -B "$file"
done > "$tmp/log"
verify
cd "$P/24-synthesis"
python3 -B cube.py > "$tmp/log"
verify
cd "$P/25-supports"
python3 -B checks.py > "$tmp/log"
verify
python3 -B checks.py "$P/21-search" > "$tmp/log"
verify Fixtures.txt
cd "$P/26-resistance"
pair="$P/21-search/inputs/pair.json"
python3 -B cap_tree.py "$pair" "$tmp/tree"
python3 -B check.py "$pair" "$tmp/tree" > "$tmp/log"
python3 -B triangles.py >> "$tmp/log"
verify
cd "$P/27-contact"
python3 -B control.py > "$tmp/log"
verify
cd "$P/28-cut"
python3 -B check.py < "$P/14-fourrows/base.json" > "$tmp/log"
verify
python3 -B make_proof.py < "$P/14-fourrows/base.json" > "$tmp/log"
verify base.hex
cd "$P/29-packing"
python3 -B check.py > "$tmp/log"
python3 -B controls.py >> "$tmp/log"
verify
cd "$P/30-pentagons"
python3 -B check.py > "$tmp/log"
python3 -B example.py >> "$tmp/log"
sed -n '/^shore types /,/^example N /p' README.md > "$tmp/expected"
diff -u "$tmp/expected" "$tmp/log"
echo "MATCH 30-pentagons/README.md $(sha256sum < "$tmp/log" | cut -c1-64)"
cd "$P/31-exchange"
python3 -B check.py > "$tmp/log"
verify
python3 -B produce.py > "$tmp/log"
verify Witnesses.json
python3 -B verify_switches.py > "$tmp/log"
verify SwitchChecks.txt
python3 -B switches.py > "$tmp/log"
verify SwitchProof.json
cd "$P/32-triple"
python3 -B rows.py > "$tmp/log"
python3 -B verify.py >> "$tmp/log"
python3 -B debt.py "$P/20-batch" >> "$tmp/log"
verify
python3 -B two_edits.py > "$tmp/log"
verify TwoEdits.txt
echo "All control transcripts matched"
