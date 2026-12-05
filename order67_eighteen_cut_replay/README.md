# Eighteen vertices and 48 edges

A hypothetical `(4,5)` graph on 18 vertices with 48 edges has a degree-five root whose link is a five-cycle and whose exterior has 12 vertices and 26 edges. Lean reduces the exterior to eight checked atlas graphs and the crossing widths to three profiles. The 24 cases in `manifest.json` are the Cartesian product of these two lists. The degree bound, five-cycle reduction, exterior coverage, and width normalization have proofs in Lean. [Root selection](../Order67FourFiveEighteenEdge48RootSelection.lean) · [Exact exterior atlas](../Order67ResidualTwelveExactAtlas.lean) · [Width normalization](../Order67FourFiveEighteenWidthOrbits.lean)

Each DIMACS file comes from the Lean projection of the forbidden configurations and sequential cardinality constraints. CaDiCaL 2.1.2 produced the LRAT traces. The executable Lean checker accepted all 24 traces, totaling 7,607 actions, after comparing each original formula byte for byte against the Lean export. [Formula definition](../Order67FourFiveEighteenCNF.lean) · [Graph-to-formula theorem](../Order67FourFiveEighteenCertifiedDensity.lean)

The kernel checks each reverse-unit-propagation addition, the exact equality of the plain and counter clauses to the Lean projection, and the final contradiction for all eight exteriors and all three widths. The theorem `residual_eighteen_edges_ge_49` therefore proves the unconditional edge floor of 49 using only `propext`, `Classical.choice`, and `Quot.sound`. [Density theorem](../Order67FourFiveEighteenRupVerifiedDensity.lean) · [RUP soundness](../Order67RupTrace.lean) · [Formula equality](../Order67FourFiveEighteenFormulaParts.lean)

## Replay

Use Lean 4.33.1 at revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib at revision `0df444a360eaa60ab8c11dca51a86af692955474`. Build the imported modules in dependency order and put their compiled directories on `LEAN_PATH`. Run these commands from the repository root to check the saved formulas and proofs, or to create a fresh package in a separate directory.

```sh
lean --run Order67FourFiveEighteenCertificateReplay.lean order67_eighteen_cut_replay
lean --run Order67FourFiveEighteenCertificateExport.lean eighteenth-cut-rebuild
python Order67FourFiveEighteenCertificates.py eighteenth-cut-rebuild --cadical cadical --lean lean
lean --run Order67FourFiveEighteenCertificateReplay.lean eighteenth-cut-rebuild
```

The manifest gives the SHA-256 of each formula and proof as stored, the toolchain versions, and the source hashes of the generator and formula definitions with line endings normalized to LF. The exterior and width indices are zero-based.

## Kernel replay

Generate the Lean replay modules from the saved and hashed formula and trace files.

```sh
python Order67FourFiveEighteenRupCertificates.py order67_eighteen_cut_replay eighteen-kernel-build
```

Add `eighteen-kernel-build` to `LEAN_PATH`. Build `Order67RupTrace`, `Order67FourFiveEighteenFormulaParts`, and `Order67FourFiveEighteenCertifiedDensity` with their imports. In the generated directory, compile the modules in this order.

1. For every exterior `i` and width `j`, compile `Order67FourFiveEighteenRup{i}_{j}Data`, then `Order67FourFiveEighteenRup{i}_{j}Steps`.
2. For every exterior `i`, compile `Order67FourFiveEighteenRup{i}Plain`. Then compile its three `Order67FourFiveEighteenRup{i}_{j}Projection` modules.
3. Compile `Order67FourFiveEighteenRupVerifiedDensity`. This is the checked entry point for the density theorem.

The generator uses at most 64 reverse-unit additions per kernel check by default. The checked Lean sources can also be generated with a smaller `--block-size` for a machine with less memory.
