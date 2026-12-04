# Twelve-vertex ten-anchor residue certificates

The tight residue in the ten-anchor bound has 12 vertices, 26 edges, no four-clique, and no independent four-set. Six vertices incident to internally bare edges force either a three-edge matching of bare edges or two disjoint bare paths of length two. Lean proves the shape reduction and transports it to fixed labels. [Shape reduction](../Order67TenResidueBareShapes.lean) · [Relabeling](../Order67TenResidueGraphLabels.lean)

The six pinned vertices give 19 matching bases and 13 path bases. For each, Lean generates a formula with edge variables on twelve labels, a positive and negative clause for each four-set, units fixing the base, bare-pin clauses, and sequential counters for exactly 26 edges. Every graph satisfying the corresponding fixed-base hypotheses gives a satisfying assignment. [Formula and soundness](../Order67TenResidueFormula.lean)

All 32 cases in the manifest are computed UNSAT cases. CaDiCaL 2.1.2 generated the binary LRAT traces. Lean's verified `Std.Tactic.BVDecide.LRAT.check` accepted each against the exact formula at runtime. The graph-to-contradiction theorem takes the checked trace results as premises. [Manifest](manifest.json) · [Graph-to-contradiction theorem](../Order67TenResidueExclusion.lean)

## Replay

Run from the repository root with the Lean 4.33.1 and Mathlib build listed in the manifest. Build the imports of `Replay.lean` and put their `.olean` directory on `LEAN_PATH`. Use a separate output directory for the copied formulas and decompressed traces.

```powershell
$out = Join-Path ([System.IO.Path]::GetTempPath()) 'order67-ten-residue-replay'
python -B order67_ten_residue_replay/Unpack.py $out
lean -j1 --run order67_ten_residue_replay/Replay.lean check $out
```

To regenerate the reference DIMACS files, run the same Lean entry point with `export` and an empty directory. Compare the resulting SHA-256 hashes with the manifest. DIMACS IDs are one more than the corresponding Lean IDs. To generate a fresh proof for any case, use `cadical -q --lrat EXPORTED.cnf OUTPUT.lrat` and check the resulting trace against the same formula.
