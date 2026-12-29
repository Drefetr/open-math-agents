#!/usr/bin/env bash
# Read the separate commits without merging. Only the temporary copy is patched.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
base=11e151991283a453d6fa95bc38288f297f328b7a
p11=ec9b64e9a31d416ab6b52807d5f125047a6f5e44
p23=d088ac2f4782c3dd9467429fe48c237daf92fa74
mode=${1:-native}
case "$mode" in
  native|negative) ;;
  *) echo 'Use native or negative' >&2; exit 2 ;;
esac

build=$(mktemp -d)
trap 'rm -rf -- "$build"' EXIT
cd "$build"
export LEAN_PATH="$PWD" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
read_pin() {
  git -C "$src" show "$1:RamseyRelative/$2" > "${3:-${2##*/}}"
}
read_pin "$base" DegreeThree/Candidates.lean
read_pin "$base" Components/Capacity.lean
for f in Capacity.patch FiniteCount.lean SevenSites.lean Obstruction.lean wasm.py wasm33.cjs; do
  read_pin "$p11" "Parallel/11-lean/$f"
done
read_pin "$p23" Parallel/23-lean/Inputs.sha256
echo "Pinned inputs from the synthesis and $p11"
sha256sum --check --strict Inputs.sha256
cat Inputs.sha256
version=$(lean --version)
echo "$version"
[[ $version == *'version 4.33.1,'* ]]

if [[ $mode == negative ]]; then
  lean -o Candidates.olean Candidates.lean
  mv Capacity.lean Original.lean
  if lean -o Original.olean Original.lean > Original.log 2>&1; then
    echo 'Unexpected success on unpatched Capacity' >&2
    exit 1
  fi
  echo 'Primary diagnostics from unpatched Capacity'
  grep -Fx 'Original.lean:31:2: error: Too many variable names provided at alternative `edge`: 5 provided, but 4 expected' Original.log
  grep -Fx 'Original.lean:39:2: error: Too many variable names provided at alternative `step`: 10 provided, but 9 expected' Original.log
  echo 'EXPECTED FAILURE unpatched Capacity'
  exit 0
fi

patch --batch --fuzz=0 Capacity.lean < Capacity.patch
old=(Join Rank Masks Criterion Shore Variants Star Audit)
own=(FreeRows FiveRows Last Reduction Centre Branches RowExamples Conflict Applications Audit35)
for m in "${old[@]}"; do read_pin "$p23" "Parallel/23-lean/$m.lean"; done
for m in "${own[@]}"; do cp "$src/$m.lean" .; done
modules=(Candidates Capacity FiniteCount SevenSites Obstruction "${old[@]}" "${own[@]}")
echo "Base $base"
echo "Round 23 $p23"
echo 'Staged SHA-256'
sha256sum "${modules[@]/%/.lean}" > staged
diff -u "$src/Staged.sha256" staged
cat staged
read_pin "$p23" Parallel/23-lean/Native.txt prior
sed -n '/^Staged SHA-256$/,/^Checking Candidates$/p' prior | sed '1d;$d' > prior.sha256
diff -u prior.sha256 <(head -13 staged)
if grep -Enw 'sorry|admit|axiom|native_decide|sorryAx' "${modules[@]/%/.lean}"; then exit 1; fi
for m in "${modules[@]}"; do
  if ! lean -o "$m.olean" "$m.lean" > "$m.log" 2>&1; then cat "$m.log" >&2; exit 1; fi
  test -s "$m.olean"
  if grep -E 'sorryAx|declaration uses .sorry.|: (error|warning)[:(]' "$m.log"; then exit 1; fi
  echo "PASS $m"
done

# Check the earlier audit byte for byte, then check all old and new reports.
sed -n '/^Checking Audit$/,/^PASS Audit$/p' prior | sed '1d;$d' > prior.audit
diff -u prior.audit Audit.log
echo 'MATCH pinned Audit.log'
cat Audit35.log
python3 - <<'PY'
from pathlib import Path
import re, sys
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for module, count in [('Audit', 32), ('Audit35', 43)]:
    source = Path(module + '.lean').read_text()
    log = Path(module + '.log').read_text()
    checks = re.findall(r'^#check (\S+)', source, re.M)
    reports = re.findall(r'^#print axioms (\S+)', source, re.M)
    if len(set(checks)) != count or len(checks) != count or checks != reports:
        sys.exit('incomplete or duplicated checks in ' + module)
    for name in checks:
        key = re.escape('Erdos151.RamseyRelative.Repair.' + name)
        if len(re.findall('^' + key + r'(?=\s)', log, re.M)) != 1:
            sys.exit('missing or duplicated signature for ' + name)
        pattern = r"^'" + key + r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])$"
        hits = re.findall(pattern, log, re.M)
        if len(hits) != 1 or {a.strip() for a in hits[0].split(',') if a.strip()} - allowed:
            sys.exit('invalid axiom report for ' + name)
    print('PASS', count, 'signature and axiom checks in', module)
PY

checker="$(lean --print-prefix)/bin/leanchecker"
# Each invocation loads Std. Run sequentially to bound peak memory.
for m in "${modules[@]}"; do "$checker" -v "$m"; done
echo "PASS kernel replay of ${#modules[@]} modules"
"$checker" -v --fresh Audit35
echo 'PASS fresh kernel replay of Audit35 with imports'
