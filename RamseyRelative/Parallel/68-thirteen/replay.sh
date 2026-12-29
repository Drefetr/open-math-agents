#!/usr/bin/env bash
# Build only the import closure of Audit68, using the pins and patch of 59.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=ef91ca1297a9101534ebece183f110f9645d2282
p59=1ad943d7bbf570823dad75738c089bb58ca2e0e5
p68=f0ba6b2965d2e38f6650a7f7b04accb4e4470513
p11=ec9b64e9a31d416ab6b52807d5f125047a6f5e44
p23=d088ac2f4782c3dd9467429fe48c237daf92fa74
p47=60548606f9a36fb06b48ee57ce06d75a68ba2df0
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_PATH="$tmp"
version=$(lean --version)
echo "$version"
[[ $version == *'version 4.33.1,'* && $version == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
checker="$(lean --print-prefix)/bin/leanchecker"

pin() {
  git -C "$src" show "$1:RamseyRelative/$2" > "${2##*/}"
}
echo "Synthesis $base"
echo "Endpoint and maximum $p59"
echo "Fifteen-site source $p68"
echo "Additional inputs $p11 $p23 $p47"
pin "$base" DegreeThree/Candidates.lean
pin "$base" Components/Capacity.lean
pin "$base" Parallel/48-synthesis/Four.lean
for f in Capacity.patch FiniteCount.lean SevenSites.lean Obstruction.lean; do
  pin "$p11" "Parallel/11-lean/$f"
done
pin "$p23" Parallel/23-lean/Rank.lean
pin "$p47" Parallel/47-lean/Assembly.lean
pin "$p47" Parallel/47-lean/Inputs.sha256
sha256sum --check --strict Inputs.sha256
patch --batch --fuzz=0 Capacity.lean < Capacity.patch
pin "$p59" Parallel/59-gap/CreditReplay.txt
prior=(Maximum Transport Counting Low Seed Expose Gap Threshold Block Critical Prepare)
for m in "${prior[@]}"; do
  pin "$p59" "Parallel/59-gap/$m.lean"
done
chain=(Candidates Capacity FiniteCount SevenSites Obstruction Rank Assembly Four "${prior[@]}")
sha256sum "${chain[@]/%/.lean}" > deps.sha256
grep -Fx -f deps.sha256 CreditReplay.txt > matched.sha256
diff -u deps.sha256 matched.sha256
echo "MATCH ${#chain[@]} staged dependency hashes in 59/CreditReplay.txt"
own=(Fifteen Thirteen Audit68)
for m in "${own[@]}"; do
  pin "$p68" "Parallel/68-thirteen/$m.lean"
  cmp "$m.lean" "$src/$m.lean"
done
sha256sum --check --strict "$src/Inputs.sha256"
mods=("${chain[@]}" "${own[@]}")
if grep -Enw 'sorry|admit|axiom|native_decide|sorryAx' "${mods[@]/%/.lean}"; then exit 1; fi
echo 'Staged SHA-256'
sha256sum "${mods[@]/%/.lean}"
for m in "${mods[@]}"; do
  if ! timeout 300s lean -j2 -o "$m.olean" "$m.lean" > "$m.log" 2>&1; then
    cat "$m.log" >&2
    exit 1
  fi
  test -s "$m.olean"
  if grep -E 'sorryAx|declaration uses .sorry.|: (error|warning)[:(]' "$m.log"; then exit 1; fi
  echo "PASS $m"
done
cat Audit68.log
python3 -B - "${own[@]}" <<'PY'
from collections import Counter
from pathlib import Path
import re
import sys

src = Path('Audit68.lean').read_text()
log = Path('Audit68.log').read_text()
names = []
for m in sys.argv[1:]:
    names.extend(re.findall(r'^theorem (\S+)', Path(m + '.lean').read_text(), re.M))
checks = re.findall(r'^#check (\S+)', src, re.M)
reports = re.findall(r'^#print axioms (\S+)', src, re.M)
if not (names == checks == reports and len(names) == len(set(names)) == 7):
    sys.exit('Audit list mismatch')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
counts = Counter()
for name in names:
    key = re.escape('Erdos151.RamseyRelative.Gap.' + name)
    if len(re.findall('^' + key + r'(?=\s)', log, re.M)) != 1:
        sys.exit('Signature mismatch for ' + name)
    pattern = r"^'" + key + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$"
    hits = re.findall(pattern, log, re.M)
    if len(hits) != 1:
        sys.exit('Dependency report mismatch for ' + name)
    used = {a.strip() for a in hits[0].split(',') if a.strip()}
    if used - allowed:
        sys.exit('Unexpected dependency for ' + name)
    counts[', '.join(sorted(used)) or 'none'] += 1
print('PASS', len(names), 'new signature and axiom reports')
for key in sorted(counts):
    print(counts[key], key)
PY

# Outside the theorem chain, the same checker must return false at cap four.
cat > Lowered.lean <<'LEAN'
import Fifteen
open Erdos151.RamseyRelative.Gap
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4000 in
example : siteTest fifteenEdge 15 4 (List.finRange 15) = false := by decide +kernel
LEAN
timeout 300s lean -j2 Lowered.lean
echo 'PASS siteTest rejects cap four on all fifteen sites'

for m in "${mods[@]}"; do timeout 300s "$checker" -v "$m"; done
echo "PASS kernel replay of ${#mods[@]} modules"
timeout 1200s "$checker" -v --fresh Audit68
echo 'PASS fresh kernel replay of Audit68 with imports'
