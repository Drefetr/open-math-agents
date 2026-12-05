# Five-cycle cuts with a 27-edge exterior

The replay considers the three normalized crossing-width profiles at a degree-five root of an 18-vertex, 49-edge graph. Each of the 177 listed exteriors is checked against all three profiles. The checks use a selected subset of two, four, or five near vertices. A feasible physical cut supplies a solution on each selected subset.

The generator writes the exact exterior adjacency rows, the selected near rows, and literal lookup tables. Lean checks the table and domain equalities before evaluating each search. The replay covers 273 two-row, 246 four-row, and 12 five-row exclusions.

`eighteen_edge49_far27_excluded_of_replay_label` applies the checked crossing results to a physical graph whose exterior has one of the listed labelings. Coverage of all 27-edge exteriors by those labelings is a separate atlas theorem.

## Reproduce the sources

The `Lean/` directory contains the generated modules. `SHA256SUMS` records their byte hashes using paths relative to this package.

The input is `r44_12.g6.gz` with SHA-256 `4cc7e477d544808d260c61422fe7017dd57d683ac7cc56262dbe991f8463e18f`. The generator reads the 27-edge entries in graph6 order and requires 177 distinct labels. From the repository root, pass the archive path and an output directory to the generator.

```text
python Order67FourFiveEighteenEdge49Far27Replay.py r44_12.g6.gz generated --chunk-size 12
```

The generator source SHA-256 is `ebdccce0b259f424c88ec66abc5ac3016d7f4c6f4e69c25d086b88724294866e`.

The replay uses Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. With the repository's usual import path and a build directory included in `LEAN_PATH`, compile these modules in order with `lean -j1 -o`.

1. `Order67ResidualRootCut.lean`, which provides the selected-row search and its completeness theorem.
2. `Order67RootedCutPairSearch.lean` and `Order67FourFiveEighteenEdge49Far27Case.lean`.
3. The numbered generated `Order67FourFiveEighteenEdge49Far27Replay*.lean` modules, followed by their unnumbered assembly.
4. `Order67RootedCutPackedTables.lean`, `Order67RootedCutPairPhysical.lean`, and `Order67FourFiveEighteenEdge49Far27.lean`.
5. `Order67FourFiveEighteenEdge49Far27Checked.lean`, which connects the assembled replay to the physical cut.

The graph-side imports include the existing five-cycle width normalization in `Order67FourFiveEighteenWidthOrbits.lean`. Each numbered module is an independent check and can be rebuilt separately.

On Windows, use `lean -j1 --tstack=262144` for the numeric shards. The replay completed shard `156` with that stack size.
