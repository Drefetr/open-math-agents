#!/usr/bin/env bash
# Rebuild the pinned four-point and merge proofs, then check the strengthened budgets.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=ef91ca1297a9101534ebece183f110f9645d2282
merge=9aea11366e58f10a979aa898329775920fad68a4
prior=d4842674e2416166b135930b6c569a277825db1a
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
echo "Four-point proof $prior"
echo "Two-block proof $merge"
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
pin "$prior" Parallel/59-gap/Replay.txt
old=(Maximum Transport Counting Low Seed Expose Gap Threshold Bridge Extremal Signed Audit59)
for m in "${old[@]}"; do
  pin "$prior" "Parallel/59-gap/$m.lean"
  cmp "$m.lean" "$src/$m.lean"
done
chain=(Candidates Capacity FiniteCount SevenSites Obstruction Rank Assembly Four "${old[@]}")
grep -E '^[0-9a-f]{64}  [[:alnum:]]+\.lean$' Replay.txt > earlier.sha256
sha256sum "${chain[@]/%/.lean}" > current.sha256
diff -u earlier.sha256 current.sha256
echo 'MATCH 20 earlier module hashes'
pin "$merge" Parallel/59-gap/MergeReplay.txt
second=(Block Critical Prepare Matching PortBound MergeRows Merge Balanced Budget DegreeBound AuditMerge)
for m in "${second[@]}"; do
  pin "$merge" "Parallel/59-gap/$m.lean"
  cmp "$m.lean" "$src/$m.lean"
done
chain+=("${second[@]}")
grep -E '^[0-9a-f]{64}  [[:alnum:]]+\.lean$' MergeReplay.txt > earlier.sha256
sha256sum "${chain[@]/%/.lean}" > current.sha256
diff -u earlier.sha256 current.sha256
echo 'MATCH 31 earlier module hashes'
own=(Translate CapCheck Circulants Strengthened FourDegrees AuditCredit)
for m in "${own[@]}"; do cp "$src/$m.lean" .; done
mods=("${chain[@]}" "${own[@]}")
if grep -Enw 'sorry|admit|axiom|native_decide|sorryAx' "${mods[@]/%/.lean}"; then exit 1; fi
echo 'Staged SHA-256'
sha256sum "${mods[@]/%/.lean}"
for m in "${mods[@]}"; do
  if ! timeout 90s lean -j2 -o "$m.olean" "$m.lean" > "$m.log" 2>&1; then
    cat "$m.log" >&2
    exit 1
  fi
  test -s "$m.olean"
  if grep -E 'sorryAx|declaration uses .sorry.|: (error|warning)[:(]' "$m.log"; then exit 1; fi
  echo "PASS $m"
done
cat AuditCredit.log
python3 -B - "${own[@]}" <<'PY'
from collections import Counter
from pathlib import Path
import re
import sys

old = Path('Audit59.log').read_text()
if not old or old not in Path('Replay.txt').read_text():
    sys.exit('Previous signature or dependency report changed')
print('MATCH Audit59.log in Replay.txt')
prev = Path('AuditMerge.log').read_text()
if not prev or prev not in Path('MergeReplay.txt').read_text():
    sys.exit('Merge signature or dependency report changed')
print('MATCH AuditMerge.log in MergeReplay.txt')
src = Path('AuditCredit.lean').read_text()
log = Path('AuditCredit.log').read_text()
names = []
for m in sys.argv[1:]:
    names.extend(re.findall(r'^theorem (\S+)', Path(m + '.lean').read_text(), re.M))
checks = re.findall(r'^#check (\S+)', src, re.M)
reports = re.findall(r'^#print axioms (\S+)', src, re.M)
if not (names == checks == reports and len(names) == len(set(names)) == 31):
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
for m in "${mods[@]}"; do timeout 90s "$checker" -v "$m"; done
echo "PASS kernel replay of ${#mods[@]} modules"
timeout 600s "$checker" -v --fresh AuditCredit
echo 'PASS fresh kernel replay of AuditCredit with imports'
