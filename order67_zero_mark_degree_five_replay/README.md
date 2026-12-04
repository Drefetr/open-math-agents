# Zero-mark degree-five incidence certificates

This archive covers order 67 with fourteen highs, ordinary independence twelve, zero eight-spoke highs, maximum bare degree ten, and maximum bare high degree five. Every grade ten has five low spokes and can serve as the center. All 410 outside groups match their Burnside counts, totaling 888,964,871 rooted graphs. The 779 rooted labels represent 508 distinct typed configurations. Terminal-pair incompatibility excludes seven, empty compulsory low pools exclude 407, and empty terminal menus exclude 91. Lean checks the three remaining refutations. [Census receipt](h5-census.jsonl) · [Case manifest](manifest.json)

Compile the [adjacent Rust scanner](../Order67FourteenHighMaxTenZeroMarkNoD.rs) with `rustc -O --crate-type cdylib` and run the [rooted census generator](../Order67FourteenHighMaxTenZeroMarkNoD.py) with `--degree 5 --root-p --native PATH` to reproduce the counts and labels. The graph supplies a valid center and a necessary terminal rank by the [Lean relabeling theorem](../Order67ZeroMarkRootLabel.lean) and [Lean rank theorem](../Order67ZeroMarkPRootRank.lean).

From the repository root, check the complete label fingerprint, regenerate the incidence blueprints, and verify each archived clause selection and proof hash.

```sh
python -B Order67FourteenHighMaxTenZeroMarkNoDIncidence.py --degree 5 --complete \
  --manifest order67_zero_mark_degree_five_replay/manifest.json \
  order67_zero_mark_degree_five_replay/h5-census.jsonl
```

With the built Lean dependencies on `LEAN_PATH`, replay every archived refutation.

```sh
for blueprint in order67_zero_mark_degree_five_replay/case-*.json; do
  case_path="${blueprint%.json}"
  lean -j1 --run Order67SequentialReplay.lean \
    "$blueprint" "$case_path.cnf" "$case_path.lrat" || exit
done
```

To regenerate the full blueprints, substitute `--emit-formulas replays-full` for the manifest argument. Run `python -B -m order67_zero_mark_no_d_replay.reduce replays-full/CASE.json replays-reduced` with the pinned PySAT version to reproduce the reduced blueprints and DIMACS. CaDiCaL 2.1.2 produces the binary traces with `cadical -q --lrat CASE.cnf CASE.lrat`.

Together with the [degree-six archive](../order67_zero_mark_no_d_replay/README.md) and the preceding reductions, this completes the computational exclusion of maximum bare degree ten in the fourteen-high branch at ordinary independence twelve. Kernel verification of the full rooted enumeration and every graph-to-incidence step remains open.

The manifest also records the [separate ambient proof](../Order67ZeroMarkDegreeFiveAmbient.lean) for the first symbolic degree-five label. Lean verifies its graph-to-formula step and the contradiction.
