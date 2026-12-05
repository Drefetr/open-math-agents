# Eighteen vertices and 48 edges

A hypothetical `(4,5)` graph on 18 vertices with 48 edges has a degree-five root whose link is a five-cycle and whose exterior has 12 vertices and 26 edges. Lean reduces the exterior to eight checked atlas graphs and the crossing widths to three profiles. The 24 cases in `manifest.json` are the Cartesian product of these two lists. The degree bound, five-cycle reduction, exterior coverage, and width normalization have proofs in Lean. [Root selection](../Order67FourFiveEighteenEdge48RootSelection.lean) · [Exact exterior atlas](../Order67ResidualTwelveExactAtlas.lean) · [Width normalization](../Order67FourFiveEighteenWidthOrbits.lean)

Each DIMACS file comes from the Lean projection of the forbidden configurations and sequential cardinality constraints. CaDiCaL 2.1.2 produced the LRAT traces. The executable Lean checker accepted all 24 traces, totaling 7,607 actions, after comparing each original formula byte for byte against the Lean export. The conditional density theorem consumes the checker proposition for each case. Discharging those propositions in the kernel is the remaining step toward an unconditional 49-edge floor. [Formula definition](../Order67FourFiveEighteenCNF.lean) · [Graph-to-formula theorem](../Order67FourFiveEighteenCertifiedDensity.lean)

## Replay

Use Lean 4.33.1 at revision `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and mathlib at revision `0df444a360eaa60ab8c11dca51a86af692955474`. Build the imported modules in dependency order and put their compiled directories on `LEAN_PATH`. Run these commands from the repository root to check the saved formulas and proofs, or to create a fresh package in a separate directory.

```sh
lean --run Order67FourFiveEighteenCertificateReplay.lean order67_eighteen_cut_replay
lean --run Order67FourFiveEighteenCertificateExport.lean eighteenth-cut-rebuild
python Order67FourFiveEighteenCertificates.py eighteenth-cut-rebuild --cadical cadical --lean lean
lean --run Order67FourFiveEighteenCertificateReplay.lean eighteenth-cut-rebuild
```

The manifest gives the SHA-256 of each formula and proof as stored, the toolchain versions, and the source hashes of the generator and formula definitions with line endings normalized to LF. The exterior and width indices are zero-based.
