#!/usr/bin/env bash
# From a Git checkout with the three pinned commits available.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b
p11=ec9b64e9a31d416ab6b52807d5f125047a6f5e44
p23=d088ac2f4782c3dd9467429fe48c237daf92fa74
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
cd "$work"
export LEAN_PATH="$PWD" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
version=$(lean --version)
echo "$version"
[[ $version == *'version 4.33.1,'* && $version == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
checker="$(lean --print-prefix)/bin/leanchecker"
read_pin() {
  git -C "$src" show "$1:RamseyRelative/$2" > "${2##*/}"
}
read_pin "$base" DegreeThree/Candidates.lean
read_pin "$base" Components/Capacity.lean
for f in Capacity.patch FiniteCount.lean SevenSites.lean Obstruction.lean; do
  read_pin "$p11" "Parallel/11-lean/$f"
done
read_pin "$p23" Parallel/23-lean/Rank.lean
echo "Inputs $base $p11 $p23"
sha256sum --check --strict "$src/Inputs.sha256"
own=(Assembly Ranks Internal Erasure Edits Signing FiniteSearch CheckGraph Decision Controls Audit47)
for m in "${own[@]}"; do cp "$src/$m.lean" .; done
modules=(Candidates Capacity FiniteCount SevenSites Obstruction Rank "${own[@]}")
if grep -Enw 'sorry|admit|axiom|native_decide|sorryAx' "${modules[@]/%/.lean}"; then exit 1; fi
compile_module() {
  local m=$1
  if ! lean -j2 -o "$m.olean" "$m.lean" > "$m.log" 2>&1; then cat "$m.log" >&2; exit 1; fi
  test -s "$m.olean"
  if grep -E 'sorryAx|declaration uses .sorry.|: (error|warning)[:(]' "$m.log"; then exit 1; fi
  echo "PASS $m"
}
compile_module Candidates
cp Capacity.lean Original.lean
if lean -j2 -o Original.olean Original.lean > Original.log 2>&1; then
  echo 'Unexpected success on unpatched Capacity' >&2
  exit 1
fi
grep -Fx 'Original.lean:31:2: error: Too many variable names provided at alternative `edge`: 5 provided, but 4 expected' Original.log
grep -Fx 'Original.lean:39:2: error: Too many variable names provided at alternative `step`: 10 provided, but 9 expected' Original.log
echo 'EXPECTED FAILURE unpatched Capacity'
patch --batch --fuzz=0 Capacity.lean < Capacity.patch
echo 'Staged SHA-256'
sha256sum "${modules[@]/%/.lean}"
for m in "${modules[@]:1}"; do compile_module "$m"; done
cat Audit47.log
python3 - "${own[@]}" <<'PY'
from pathlib import Path
from collections import Counter
import re, sys
audit = Path('Audit47.lean').read_text()
log = Path('Audit47.log').read_text()
checks = re.findall(r'^#check (\S+)', audit, re.M)
reports = re.findall(r'^#print axioms (\S+)', audit, re.M)
public = []
for module in sys.argv[1:]:
    scope = ''
    for line in Path(module + '.lean').read_text().splitlines():
        if line == 'namespace Controls':
            scope = 'Controls.'
        if line.startswith('theorem '):
            public.append(scope + line.split()[1])
if not (public == checks == reports and len(set(checks)) == len(checks) == 64):
    sys.exit('incomplete or duplicated audit')
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
counts = Counter()
for name in checks:
    key = re.escape('Erdos151.RamseyRelative.Triple.' + name)
    if len(re.findall('^' + key + r'(?=\s)', log, re.M)) != 1:
        sys.exit('bad signature count for ' + name)
    pattern = r"^'" + key + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$"
    hits = re.findall(pattern, log, re.M)
    if len(hits) != 1:
        sys.exit('bad axiom count for ' + name)
    used = {s.strip() for s in hits[0].split(',') if s.strip()}
    if used - allowed:
        sys.exit('unexpected dependency for ' + name)
    counts[', '.join(sorted(used)) or 'none'] += 1
print('PASS', len(public), 'signature and axiom reports')
for key in sorted(counts):
    print(counts[key], key)
PY
for m in "${modules[@]}"; do "$checker" -v "$m"; done
echo "PASS kernel replay of ${#modules[@]} modules"
"$checker" -v --fresh Audit47
echo 'PASS fresh kernel replay of Audit47 with imports'
