# Round 6 assembly interfaces

Start at `ec36dac83749dea747cebcba658966d24645b8a3` on `research/rr-60-synthesis`, identical to the reference. The assembly branch was absent. Import `R6Contracts` with 58 at `d387151802181d2f64e2ba4bb207ea3619ef379e` in a disposable Lean directory. Only `HostPrice` is imported. Use `open Price58 Price58.Walk Price58.R6` and qualify record names by `Contracts.` to keep independent declarations usable.

| Provider | Type in `Price58.R6.Contracts` | Division of work |
|---|---|---|
| 70 | `FibreAmplification` | `amplify` has this type. |
| 71 | `MakeNegative` | Produce the incident edges xy, yz with common tip y and forced opposite colours. The standalone `Negative.Sender` of 71 can be adapted here. |
| 72 | `MakeCore` | Construct the whole finite rooted core with all copies and one reference. No pruning of bare core edges required. 76 transports the copies, links and signing into larger graphs. |
| 73 | `MakeLeaves` | Keep the same core Q. The private graph and marker embedding specify all added edges. 76 adapts the already published `Price58.R6.LeafKit`. |
| 74 | `MakeLayer` | Build one layer, including its local selector, cover, cap and private contact surplus. An embedding into a larger old type is allowed. The surplus margin absorbs up to q−1 bare core edges. 76 moves the local data to each copy. |
| 75 | `MakeOuter` | Supply `OuterFrame D L m` with common f, one embedding for each active layer, the unsigned Raw data, initial surplus and outer counts. 76 derives core properties through any one copy and constructs Host. |

The first three inputs to 75 after the budget and positivity are the cube parameter, its bound and the design. Both cube and rank premises are available. Private counts use `Y.disjSum ∅`. The outer constructor may use just a chosen instance of the layer for the actual core. If a local record is already in use, preserve it and export the corresponding fields or a theorem producing a Host from the same core and layer. Adapters belong in 76. No component imports Assembly76. The bare-exterior condition concerns the target graph's ambient marks, including triangles through a root.

Run 58's own script in its clean directory first. In a separate import directory with 58 compiled and the pinned mathlib on LEAN_PATH, run

```sh
for m in R6Contracts AuditContracts76; do
  lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean" && leanchecker -v "$m" || exit 1
done
leanchecker -v --fresh AuditContracts76
```
