#!/usr/bin/env bash
# Rebuild the pinned Std chain and the signed-host applications.
set -euo pipefail
mode=${1:---full}
case "$mode" in
  --full|--core|--sources) ;;
  *) echo "usage: bash replay.sh [--full|--core|--sources]" >&2; exit 2 ;;
esac
p59=1ad943d7bbf570823dad75738c089bb58ca2e0e5
p68=f0ba6b2965d2e38f6650a7f7b04accb4e4470513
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

mods=(Candidates Capacity FiniteCount SevenSites Obstruction Rank Assembly Four)
stage59() {
  local rev=$1 log=$2 m
  shift 2
  pin "$rev" "Parallel/59-gap/$log"
  for m in "$@"; do
    pin "$rev" "Parallel/59-gap/$m.lean"
    git -C "$src" show "$p59:RamseyRelative/Parallel/59-gap/$m.lean" | cmp - "$m.lean"
    mods+=("$m")
  done
  grep -E '^[0-9a-f]{64}  [[:alnum:]]+\.lean$' "$log" > expected
  sha256sum "${mods[@]/%/.lean}" > actual
  diff -u expected actual
  echo "MATCH ${#mods[@]} staged modules against $log"
}
stage59 "$prior" Replay.txt Maximum Transport Counting Low Seed Expose Gap Threshold Bridge Extremal Signed Audit59
stage59 "$merge" MergeReplay.txt Block Critical Prepare Matching PortBound MergeRows Merge Balanced Budget DegreeBound AuditMerge
stage59 "$p59" CreditReplay.txt Translate CapCheck Circulants Strengthened FourDegrees AuditCredit

own=(ReturnThree TripleBudget)
audit=Audit69
for m in "${own[@]}" Audit69; do cp "$src/$m.lean" .; done
if [[ $mode == --core ]]; then
  # Build the explicit-parameter version even if 68 is unavailable.
  audit=Core69
  {
    echo 'import TripleBudget'
    echo 'namespace Erdos151.RamseyRelative.Gap'
    sed -n '/^#print RootCover$/,/^-- Specializations$/p' Audit69.lean
    echo 'end Erdos151.RamseyRelative.Gap'
  } > Core69.lean
  grep -Ev '  (Fifteen|Thirteen)\.lean$' "$src/Inputs.sha256" > core.sha256
  sha256sum --check --strict --quiet core.sha256
else
  echo "Thirteen-point proof $p68"
  for m in Fifteen Thirteen; do pin "$p68" "Parallel/68-thirteen/$m.lean"; done
  mods+=(Fifteen Thirteen)
  sha256sum --check --strict --quiet "$src/Inputs.sha256"
fi
own+=("$audit")
mods+=("${own[@]}")
if grep -Enw 'sorry|admit|axiom|native_decide|sorryAx' "${mods[@]/%/.lean}"; then exit 1; fi
python3 -B - "$audit" "${mods[@]}" <<'PY'
from pathlib import Path
import re
import sys

audit = sys.argv[1]
staged = {'Std'}
for m in sys.argv[2:]:
    src = Path(m + '.lean').read_text()
    for dep in re.findall(r'^import (\S+)', src, re.M):
        if dep not in staged:
            sys.exit(f'Unstaged import {dep} in {m}')
    staged.add(m)
names = []
for m in ['ReturnThree', 'TripleBudget', audit]:
    names.extend(re.findall(r'^theorem (\w+)', Path(m + '.lean').read_text(), re.M))
src = Path(audit + '.lean').read_text()
checks = re.findall(r'^#check (\S+)', src, re.M)
reports = re.findall(r'^#print axioms (\S+)', src, re.M)
if not (names == checks == reports and len(names) == len(set(names))):
    sys.exit('Public audit inventory mismatch')
Path('names').write_text('\n'.join(names) + '\n')
print('MATCH', len(staged)-1, 'modules in import order and', len(names), 'audit pairs')
PY
if [[ $mode == --sources ]]; then echo 'Source checks only, no Lean run'; exit 0; fi

export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_PATH="$tmp"
version=$(lean --version)
echo "$version"
[[ $version == *'version 4.33.1,'* && $version == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
checker="$(lean --print-prefix)/bin/leanchecker"

for m in "${mods[@]}"; do
  if ! timeout 300s lean -j2 -o "$m.olean" "$m.lean" > "$m.log" 2>&1; then
    cat "$m.log" >&2
    exit 1
  fi
  test -s "$m.olean"
  if grep -E 'sorryAx|declaration uses .sorry.|: (error|warning)[:(]' "$m.log"; then exit 1; fi
  echo "PASS $m"
done
cat "$audit.log"
python3 -B - "$audit" <<'PY'
from pathlib import Path
import re
import sys

log = Path(sys.argv[1] + '.log').read_text()
names = Path('names').read_text().splitlines()
for name in names:
    key = re.escape('Erdos151.RamseyRelative.Gap.' + name)
    if len(re.findall('^' + key + r'(?=\s)', log, re.M)) != 1:
        sys.exit('Signature missing or repeated for ' + name)
    pattern = r"^'" + key + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$"
    hits = re.findall(pattern, log, re.M)
    if len(hits) != 1:
        sys.exit('Axiom report missing or repeated for ' + name)
    used = {a.strip() for a in hits[0].split(',') if a.strip()}
    if used - {'propext', 'Classical.choice', 'Quot.sound'}:
        sys.exit('Unexpected dependency for ' + name)
print('PASS', len(names), 'signatures and axiom reports')
PY
for m in "${mods[@]}"; do timeout 300s "$checker" -v "$m"; done
echo "PASS kernel replay of ${#mods[@]} modules"
timeout 900s "$checker" -v --fresh "$audit"
echo "PASS fresh kernel replay of $audit with imports"
