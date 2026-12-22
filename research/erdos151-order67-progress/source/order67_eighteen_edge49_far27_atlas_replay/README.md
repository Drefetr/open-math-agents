# Checking the twelve-vertex atlas at 27 edges

The scope is simple graphs on twelve vertices with 27 edges, no four-clique, and no independent four-set. The proof chooses a minimum-degree vertex. Its degree is three or four, so the checked triangle-free atlases give labels for both sides of its root cut. The crossing width is exact by the edge partition.

There are 152 exact width profiles across 32 side-label pairs with a nonempty width menu. The other 31 side-label pairs have a checked empty menu. The finite row and pair search has 16,442 completions. Of these, 4,628 violate the exterior degree floor and 3,184 fail the independent near-triple condition. The other 8,630 cuts have 542 representatives under side relabeling, which give isomorphisms to the 177 target exteriors.

The Boolean search is proved complete for any assignment satisfying its row domains and pair constraints. The graph layer checks the literal pair tables, width domains, side permutations, and each target isomorphism. Every route checks the complete reindexed crossing tuple. The program that generates route keys and witnesses is outside the proof's trust boundary.

## Rebuild the certificate sources

Use `r44_12.g6.gz` with SHA-256 `4cc7e477d544808d260c61422fe7017dd57d683ac7cc56262dbe991f8463e18f`. The other input is the repository's checked triangle-free atlas data.

```text
python Order67ResidualTwelveExactAtlasTwentySevenCertificates.py --graph6 r44_12.g6.gz --output generated-atlas --save-evidence rooted-12-27.json --save-groups cases.jsonl
python Order67ResidualTwelveExactAtlasTwentySevenLiftCertificates.py --source generated-atlas --evidence rooted-12-27.json --groups cases.jsonl --output generated-lift
```

The rooted evidence can also be supplied to `--evidence` to regenerate the same Lean sources without repeating the Python census. The generator uses Python 3.13 and the standard library. `SHA256SUMS` gives the expected hashes of the numeric `KernelBatch*` modules from `generated-atlas` and the graph and metadata sources from `generated-lift`.

## Replay the proofs

The toolchain is Lean 4.33.1 at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. Compile into a build directory on `LEAN_PATH` with `lean -j1 -o`. On Windows the tested stack flag is `--tstack=262144`.

1. Compile `Order67ResidualTwelveExactAtlasTwentySevenKernelSearch.lean` and the twelve `Order67ResidualTwelveExactAtlasTwentySevenKernelBatch*` modules. Compile `Order67ResidualTwelveExactAtlasTwentySevenIsoCheck.lean`, then `Order67ResidualTwelveExactAtlasTwentySevenIsoTargetData.lean` and the ten `Order67ResidualTwelveExactAtlasTwentySevenIsoFacts*` modules. These modules use only `Std` and the build directory in `LEAN_PATH`.
2. Use the repository’s normal Mathlib and graph-proof paths for `Order67ResidualTwelveExactAtlasTwentySevenPhysical.lean`, `Order67ResidualTwelveExactAtlasTwentySevenKernelBridge.lean`, and `Order67ResidualTwelveExactAtlasTwentySevenIsoSound.lean`. Build the earlier 177-label crossing replay to supply its target rows.
3. Compile the graph modules in `Lean/GRAPH_ORDER.txt`, then `Order67ResidualTwelveExactAtlasTwentySevenDegree3.lean` and `Order67ResidualTwelveExactAtlasTwentySevenDegree4.lean`.
4. Compile `Order67ResidualTwelveExactAtlasTwentySeven.lean` and check the axiom audit of `residual_twelve_twenty_seven_atlas`.
5. Compile `Order67FourFiveEighteenEdge49Far27Verified.lean` to check the 27-edge exterior exclusion in the original eighteen-vertex graph. It uses the general exterior labeling theorem from the 26-edge branch’s projection module and the checked 27-edge crossing replay.

The numerical phase took 1,433.1 CPU seconds across the twelve batches and peaked at 4,013 MiB on one logical core. The separate graph phase uses the numerical certificate theorems and checks that their data agree with the actual graph and the earlier crossing atlas.
