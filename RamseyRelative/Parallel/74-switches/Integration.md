# Downstream verification with 75 and 76

The layer source is [6eb63f94](https://github.com/Drefetr/open-math-agents/commit/6eb63f94daef43aeeb1c484201b53b30f102edc8). The other inputs of the layer itself are fixed in [Pins.json](Pins.json). This separate test uses additional commits below. No file from another branch is copied into the submitted source tree.

| Branch after `research/rr-` | Pinned commit |
|---|---|
| `70-partite` | `b04a3f7678a0f04d8a0deef312ff1a55879a50b0` |
| `71-negative` | `77ef848c48a2c416a137ffee933a7937e4babb90` |
| `72-core` | `443761377a77f9f7e604d3e474b506a41a76d6e2` |
| `75-outer` | `5a597252853d8df757cce217f35b006fcef759de` |
| `76-assembly` | `d5d707508a4b63e21c0ccd3d10a39c6b01181456` |

The last commit includes the same `R6Contracts` source as `44291322`. The test imports the two downstream modules together **only at the external entry point**. Neither provider is imported by a component of 74. All source bytes were compared to the listed Git objects.

* [Realise75](https://github.com/Drefetr/open-math-agents/blob/5a597252853d8df757cce217f35b006fcef759de/RamseyRelative/Parallel/75-outer/Realise75.lean) uses `layerForCore` with `core72` and `outer75`. For every positive $h$ and every finite `Design V h` it proves `∃ m₀, ∀ m ≥ m₀, Walk.Realised D m`. Its `unbounded_price75` uses 58's design and transfer to obtain the unbounded host conclusion with no provider hypothesis. The fixed layer constructed by 74 exhausts its old labels, as used separately in `fullLayer75` for the all-label copy condition.
* [Assembly76](https://github.com/Drefetr/open-math-agents/blob/d5d707508a4b63e21c0ccd3d10a39c6b01181456/RamseyRelative/Parallel/76-assembly/Assembly76.lean) accepts `makeLayer` as its first argument to `from_layer_and_outer`. That particular application still quantifies over `Contracts.MakeOuter`. It checks compatibility with the generic assembly. The concrete proof from 75 above does not need this extra premise.

## Reproduce the check

Use the same compiler and mathlib pin as the [main replay](README.md). Make all the listed commits available to Git. In addition to the imports in the main replay, prepare mathlib's `Mathlib.Combinatorics.HalesJewett`, `Mathlib.Data.Fintype.Pi` and `Mathlib.Data.Fintype.EquivFin`. For example, run `lake exe cache get` on those names in the prepared mathlib checkout. The following Bash commands run from the repository root with `math` set to the absolute path of that checkout. They build all components in an empty overlay. The transcript of the additional checks is [Integration.txt](Integration.txt). Independent module chains may be compiled in parallel.

```bash
set -euo pipefail
unset LEAN_PATH
export LEAN_NUM_THREADS=2 LC_ALL=C
test "$(git -C "$math" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
paths=$(cd "$math" && lake env printenv LEAN_PATH)
bin=$(cd "$math" && lean --print-prefix)/bin
"$bin/lean" --version | grep -F 'version 4.33.1,'
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
base=RamseyRelative/Parallel
stage_sources() {
  local pin=$1 folder=$2 name
  shift 2
  for name in "$@"; do
    git show "$pin:$base/$folder/$name.lean" > "$work/$name.lean"
  done
}
host=(PriceIndex CubeBase CubeConnect CubeDiameterUnion CubeDiameter CubeGeometry
  CubeHomes CubeMajority CubeDesign GroupBase GroupDamage GroupProfile GroupLower
  OuterBase OuterCap CubeSupport GroupPair GroupChoice StarGraph StarTrace BareModel
  SidePrice ExtensionGraph ActualPrice RootWalk HostCap LayerResponse SelectorData
  Pentagons SenderCentre Signing SignalLinks HostData HostPrice)
switches=(SwitchInput74 SwitchBase74 SwitchBare74 SwitchCap74 SwitchCovers74
  SwitchSelector74 SwitchMap74 LayerKit74 SwitchContract74 Switches74)
core=(Glue72 Chain72 Rim72 Transport72 Thin72 Core72)
outer=(OuterLayout75 OuterMarkers75 OuterGraph75 OuterRaw75 OuterCapMap75
  OuterSelector75 OuterSignals75 OuterCopies75 Outer75 Realise75)
stage_sources d387151802181d2f64e2ba4bb207ea3619ef379e 58-audit "${host[@]}"
stage_sources 4eb1c3ea72ed252de9eacb50c685e9b35690e78e 73-leaves Leaves73
stage_sources 44291322ce6f39f10d31a222cea50eaa291fb119 76-assembly R6Contracts
stage_sources 6eb63f94daef43aeeb1c484201b53b30f102edc8 74-switches "${switches[@]}"
stage_sources b04a3f7678a0f04d8a0deef312ff1a55879a50b0 70-partite Partite70
stage_sources 77ef848c48a2c416a137ffee933a7937e4babb90 71-negative Negative71 NegativeContract71
stage_sources 443761377a77f9f7e604d3e474b506a41a76d6e2 72-core "${core[@]}"
stage_sources d5d707508a4b63e21c0ccd3d10a39c6b01181456 76-assembly Transport76 Assembly76
stage_sources 5a597252853d8df757cce217f35b006fcef759de 75-outer "${outer[@]}"
cd "$work"
export LEAN_PATH="$PWD:$paths"
cat > Overlay74.lean <<'LEAN'
import Realise75
import Assembly76

open Price58 Price58.Walk Price58.R6
#check Price58.R6.makeLayer
#check Price58.R6.realise75
#check Price58.R6.unbounded_price75
#print axioms Price58.R6.realise75
#print axioms Price58.R6.unbounded_price75
example (outer : Contracts.MakeOuter) :
    ∀ h : ℕ, 0 < h → ∃ r, h < r ∧ ∃ m₀, ∀ m ≥ m₀, Achieved h r m :=
  from_layer_and_outer makeLayer outer
LEAN
for mod in "${host[@]}" Leaves73 R6Contracts "${switches[@]}" Transport76 \
  Partite70 Negative71 NegativeContract71 "${core[@]}" Assembly76 "${outer[@]}" Overlay74; do
  echo "checking $mod"
  "$bin/lean" -j2 -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
"$bin/leanchecker" -v --fresh Overlay74
echo 'Combined fresh replay passed'
```
