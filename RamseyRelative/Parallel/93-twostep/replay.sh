#!/usr/bin/env bash
# Run in a Git checkout with the pinned histories. Alternatively pass a
# directory of the 42 flat, patched .lean inputs and 69Inputs.sha256.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
if [[ $# -eq 1 ]]; then
  flat=$(cd "$1" && pwd)
fi
cd "$out"
pin() {
  git -C "$src" show "$1:RamseyRelative/$2" > "${3:-${2##*/}}"
}
if [[ $# -eq 0 ]]; then
  p48=ef91ca1297a9101534ebece183f110f9645d2282
  p11=ec9b64e9a31d416ab6b52807d5f125047a6f5e44
  p23=d088ac2f4782c3dd9467429fe48c237daf92fa74
  p47=60548606f9a36fb06b48ee57ce06d75a68ba2df0
  p59=1ad943d7bbf570823dad75738c089bb58ca2e0e5
  p68=de8c1005d2c2ef5a15981fbef4e486c56ff72199
  p69=e4864bf5430e5c46b351187b459ea82e0151e535
  pin "$p48" DegreeThree/Candidates.lean
  pin "$p48" Components/Capacity.lean
  pin "$p48" Parallel/48-synthesis/Four.lean
  for name in Capacity.patch FiniteCount.lean SevenSites.lean Obstruction.lean; do
    pin "$p11" "Parallel/11-lean/$name"
  done
  pin "$p23" Parallel/23-lean/Rank.lean
  pin "$p47" Parallel/47-lean/Assembly.lean
  pin "$p47" Parallel/47-lean/Inputs.sha256
  sha256sum --strict -c Inputs.sha256
  patch --batch --fuzz=0 Capacity.lean < Capacity.patch
  pin "$p69" Parallel/69-return/Inputs.sha256 69Inputs.sha256
elif [[ $# -eq 1 ]]; then
  cp "$flat/69Inputs.sha256" .
else
  exit 2
fi
echo 'b3bba90fb1f012f4efea0952cdf0d1af7da41e49218efa49f8d7cb0e7811debf  69Inputs.sha256' | sha256sum --strict -c -
mapfile -t modules < <(awk '{print $2}' 69Inputs.sha256)
[[ ${#modules[@]} -eq 42 ]]
for f in "${modules[@]}"; do
  if [[ $# -eq 1 ]]; then
    cp "$flat/$f" .
  elif [[ ! -f $f ]]; then
    case "$f" in
      Fifteen.lean|Thirteen.lean) pin "$p68" "Parallel/68-thirteen/$f" ;;
      ReturnThree.lean|TripleBudget.lean|Audit69.lean) pin "$p69" "Parallel/69-return/$f" ;;
      *) pin "$p59" "Parallel/59-gap/$f" ;;
    esac
  fi
done
sha256sum --strict -c 69Inputs.sha256
cp "$src/Shared93.lean" .
export LEAN_PATH="$out" ELAN_TOOLCHAIN=leanprover/lean4:v4.33.1
version=$(lean --version)
echo "$version"
[[ $version == *'version 4.33.1,'* && $version == *819816b2e0a3bf405af45ae5c7af2491d8f5bee6* ]]
if grep -Enw 'sorry|admit|axiom|native_decide|sorryAx' *.lean; then exit 1; fi
for f in "${modules[@]}" Shared93.lean; do
  echo "Building $f"
  lean -j2 -o "${f%.lean}.olean" "$f" > "$f.log" 2>&1 || { cat "$f.log"; exit 1; }
  if grep -E ': (error|warning)[:(]|sorryAx' "$f.log"; then exit 1; fi
done
cat Shared93.lean.log
for theorem in profile replace nine hit_gain; do
  name="Erdos151.RamseyRelative.Gap.Shared93.$theorem"
  grep -Fqx "'$name' depends on axioms: [propext, Classical.choice, Quot.sound]" Shared93.lean.log
done
leanchecker -v Shared93
leanchecker -v --fresh Shared93
echo 'PASS Shared93 with imports'
