#!/usr/bin/env bash
# Run from a Git checkout with the four pinned commits available.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=ef91ca1297a9101534ebece183f110f9645d2282
p11=ec9b64e9a31d416ab6b52807d5f125047a6f5e44
p23=d088ac2f4782c3dd9467429fe48c237daf92fa74
p47=60548606f9a36fb06b48ee57ce06d75a68ba2df0
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cd "$tmp"
export ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
export LEAN_PATH="$tmp/build"
version=$(lean --version)
echo "$version"
[[ $version == *'version 4.33.1,'* && $version == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
checker="$(lean --print-prefix)/bin/leanchecker"
pin() {
  local path=$2
  mkdir -p "$(dirname "$path")"
  git -C "$src" show "$1:RamseyRelative/$path" > "$path"
}
echo "Synthesis $base"
pin "$base" DegreeThree/Candidates.lean
pin "$base" Components/Capacity.lean
for f in Four.lean Four.txt four.sh; do pin "$base" "Parallel/48-synthesis/$f"; done
for f in Capacity.patch FiniteCount.lean SevenSites.lean Obstruction.lean; do
  pin "$p11" "Parallel/11-lean/$f"
done
pin "$p23" Parallel/23-lean/Rank.lean
for f in Assembly.lean Inputs.sha256; do pin "$p47" "Parallel/47-lean/$f"; done
echo "Additional imports $p11 $p23 $p47"
p="$tmp/Parallel"
timeout 400s bash "$p/48-synthesis/four.sh" "$p" > four.log
diff -u "$p/48-synthesis/Four.txt" four.log
echo 'MATCH 48-synthesis/Four.txt'
cat four.log
mkdir build
cd build
cp ../DegreeThree/Candidates.lean ../Components/Capacity.lean \
   "$p/11-lean"/{Capacity.patch,FiniteCount.lean,SevenSites.lean,Obstruction.lean} \
   "$p/23-lean/Rank.lean" "$p/47-lean/Assembly.lean" "$p/48-synthesis/Four.lean" .
sha256sum --check --strict "$p/47-lean/Inputs.sha256"
patch --batch --fuzz=0 Capacity.lean < Capacity.patch
own=(Maximum Transport Counting Low Seed Expose Gap Threshold Bridge Extremal Signed Audit59)
for m in "${own[@]}"; do cp "$src/$m.lean" .; done
mods=(Candidates Capacity FiniteCount SevenSites Obstruction Rank Assembly Four "${own[@]}")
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
cat Audit59.log
python3 -B - "${own[@]}" <<'PY'
from collections import Counter
from pathlib import Path
import re
import sys

src = Path('Audit59.lean').read_text()
log = Path('Audit59.log').read_text()
names = []
for m in sys.argv[1:]:
    names.extend(re.findall(r'^theorem (\S+)', Path(m + '.lean').read_text(), re.M))
checks = re.findall(r'^#check (\S+)', src, re.M)
reports = re.findall(r'^#print axioms (\S+)', src, re.M)
if not (names == checks == reports and len(names) == len(set(names)) == 55):
    sys.exit('Audit list mismatch')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
counts = Counter()
for name in names:
    key = re.escape('Erdos151.RamseyRelative.Gap.' + name)
    if len(re.findall('^' + key + r'(?=\s)', log, re.M)) != 1:
        sys.exit('Missing or duplicated signature for ' + name)
    pattern = r"^'" + key + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$"
    hits = re.findall(pattern, log, re.M)
    if len(hits) != 1:
        sys.exit('Missing or duplicated report for ' + name)
    used = {a.strip() for a in hits[0].split(',') if a.strip()}
    if used - allowed:
        sys.exit('Unexpected axiom dependency for ' + name)
    counts[', '.join(sorted(used)) or 'none'] += 1
print('PASS', len(names), 'signature and axiom reports')
for key in sorted(counts):
    print(counts[key], key)
PY
for m in "${mods[@]}"; do timeout 90s "$checker" -v "$m"; done
echo "PASS kernel replay of ${#mods[@]} modules"
timeout 600s "$checker" -v --fresh Audit59
echo 'PASS fresh kernel replay of Audit59 with imports'
