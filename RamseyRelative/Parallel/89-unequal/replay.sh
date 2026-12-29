#!/usr/bin/env bash
# Run from a checkout containing these commits. Only the temporary overlay is built.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1 LEAN_PATH="$PWD" LEAN_NUM_THREADS=2
version=$(lean --version)
echo "$version"
[[ $version == *'version 4.33.1,'* && $version == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
checker="$(lean --print-prefix)/bin/leanchecker"

# Reconstruct the same patched inputs as replay-credit.sh, taking the
# module list and all 37 source digests from the pinned transcript.
base=ef91ca1297a9101534ebece183f110f9645d2282
p11=ec9b64e9a31d416ab6b52807d5f125047a6f5e44
p23=d088ac2f4782c3dd9467429fe48c237daf92fa74
p47=60548606f9a36fb06b48ee57ce06d75a68ba2df0
p59=1ad943d7bbf570823dad75738c089bb58ca2e0e5
pin() {
  git -C "$src" show "$1:RamseyRelative/$2" > "${2##*/}"
}
pin "$base" DegreeThree/Candidates.lean
pin "$base" Components/Capacity.lean
pin "$base" Parallel/48-synthesis/Four.lean
for f in Capacity.patch FiniteCount.lean SevenSites.lean Obstruction.lean; do
  pin "$p11" "Parallel/11-lean/$f"
done
pin "$p23" Parallel/23-lean/Rank.lean
pin "$p47" Parallel/47-lean/Assembly.lean
pin "$p47" Parallel/47-lean/Inputs.sha256
sha256sum --check --strict --quiet Inputs.sha256
patch --batch --fuzz=0 Capacity.lean < Capacity.patch
pin "$p59" Parallel/59-gap/CreditReplay.txt
grep -E '^[0-9a-f]{64}  [[:alnum:]]+\.lean$' CreditReplay.txt > credit.sha256
mapfile -t files < <(awk '{print $2}' credit.sha256)
[[ ${#files[@]} == 37 ]]
for f in "${files[@]:8}"; do
  pin "$p59" "Parallel/59-gap/$f"
done
sha256sum --check --strict --quiet credit.sha256
echo "PASS 37 credit source hashes"

cp "$src/Exposure.lean" .
sha256sum Exposure.lean
if grep -Enw 'sorry|admit|axiom|native_decide|sorryAx' *.lean; then exit 1; fi
for f in "${files[@]}" Exposure.lean; do
  if ! lean -j2 -DwarningAsError=true -o "${f%.lean}.olean" "$f" > "$f.log" 2>&1; then
    cat "$f.log" >&2
    exit 1
  fi
  echo "PASS $f"
done
cat Exposure.lean.log
python3 -B - <<'PY'
import re
from pathlib import Path

src = Path('Exposure.lean').read_text()
log = Path('Exposure.lean.log').read_text()
names = re.findall(r'^theorem (\w+)', src, re.M)
checks = re.findall(r'^#check (\w+)', src, re.M)
reports = re.findall(r'^#print axioms (\w+)', src, re.M)
if not names or names != checks or checks != reports:
    raise SystemExit('Audit list mismatch')
for name in names:
    key = re.escape('Erdos151.RamseyRelative.Gap.' + name)
    if len(re.findall('^' + key + r'(?=\s)', log, re.M)) != 1:
        raise SystemExit('Signature mismatch for ' + name)
    hits = re.findall("^'" + key + r"' depends on axioms: \[([^\]]+)\]$", log, re.M)
    if len(hits) != 1 or set(hits[0].split(', ')) - {'propext', 'Quot.sound', 'Classical.choice'}:
        raise SystemExit('Dependency mismatch for ' + name)
print('PASS', len(names), 'signature and dependency reports')
PY
"$checker" -v Exposure
"$checker" -v --fresh Exposure
echo "PASS Exposure kernel replay including fresh replay with imports"
