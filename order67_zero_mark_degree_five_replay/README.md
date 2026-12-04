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

For `case-360b36b6`, Lean derives a satisfying assignment to the exact archived 431-clause formula from an ambient realization of the labeled graph. Four required shared lows supply the four mask-pool clauses. At source 10 the two discarded old lows account for the first counter, and one remaining unit of excess accounts for the second. A kernel-checked refutation supplies the contradiction. The same Lean source compares the reflected formula and trace with the three archived files.

```sh
case_path=order67_zero_mark_degree_five_replay/case-360b36b6ac1b03a5cf8994ca98fe2e2c528089adca81e917f90d56441f554db9
lean -j1 --run Order67ArchivedFiveFormula.lean \
  "$case_path.json" "$case_path.cnf" "$case_path.lrat"
```

[Ambient graph-to-formula theorem](../Order67ZeroMarkDegreeFiveArchiveAmbient.lean) · [Kernel refutation](../Order67ArchivedFiveFormula.lean)

Lean proves direct ambient exclusions for `case-db7d73212` and `case-e3bf6b627`. A zero-excess receiving terminal contains the center and the compulsory partners, making their common-low witnesses distinct. A second terminal can discard at most two old lows. Its remaining excess bounds the number of retained witnesses whose partners already have two selected-high contacts. [Second archived case](../Order67ZeroMarkDegreeFiveSecondArchive.lean) · [Third archived case](../Order67ZeroMarkDegreeFiveThirdArchive.lean)

The 730- and 761-clause formulas also have kernel-checked refutations. Each proof checks consecutive RUP and deletion segments against explicit clause snapshots. The archive runners compare the explicit CNF and the generated sequential encoding with the archived DIMACS, and compare the reflected proof with the exact LRAT bytes and parsed actions. The generated-encoding comparison is a runtime check. [730-clause proof](../Order67ArchivedFiveDbFormula.lean) · [761-clause proof](../Order67ArchivedFiveE3Formula.lean) · [Segment exporter](../Order67ArchivedFiveSegments.py)

With the case's built Lean modules on `LEAN_PATH`, run `lean -j1 --run Order67ArchivedFiveDbRun.lean CASE.json CASE.cnf CASE.lrat` for `db7d73212`, or use `Order67ArchivedFiveE3Run.lean` for `e3bf6b627`. To regenerate their snapshot modules, run `python -B Order67ArchivedFiveSegments.py Db CASE.cnf CASE.lrat OUTPUT` or substitute `E3` for the third case.

Together with the [degree-six archive](../order67_zero_mark_no_d_replay/README.md) and the preceding reductions, this completes the computational exclusion of maximum bare degree ten in the fourteen-high branch at ordinary independence twelve. Kernel verification of the full rooted enumeration and every graph-to-incidence step remains open.

The [rooted coverage pilot](coverage_pilot/README.md) reproduces the eight surviving orbits at the initial screens for outside topology 250 and verifies their propositional coverage by LRAT.

The [physical outside-graph theorem](../Order67DegreeFiveOutsideExclusions.lean) reconstructs the rooted high graph at an actual bare degree-ten center. It proves that the outside graph is triangle-free, has maximum degree at most five, and avoids topologies 250 and 251 up to isomorphism.

For topology 249, the two optimistic support screens leave 79 rooted orbits. Lean checks the 414 relabeling witnesses in the catalogue, and its verified LRAT checker accepts the exact 14,037-clause coverage refutation. The raw-cut table records a local spoke-cap reduction sequence for each of the 79 representatives. [Coverage replay](coverage_group_249/lean_compiled/README.md) · [Raw-cut table](coverage_group_249/raw-cases.json)

Topology 306 has 59 surviving rooted orbits and 399 checked labeled images. The ambient exclusion theorems for 249 and 306 take LRAT and raw-cut acceptance as premises. Lean replayed both archived traces and all 138 raw-cut sequences. [Topology 249 ambient replay](coverage_group_249/lean_compiled/README.md#compose-with-the-ambient-exclusion) · [Topology 306 catalogue and ambient replay](coverage_group_306/README.md)

For topology 409, Lean derives the permitted global XII supports from the complete bipartite shape. The local budget at each singly attached old high forces a smaller spoke cap, after which the global budget contradicts the column capacities. The direct ambient theorem uses only standard Lean axioms. [Written proof](../Order67RootCoverageGroup409.md) · [Ambient theorem](../Order67RootCoverageGroup409.lean)

The manifest also records the [separate ambient proof](../Order67ZeroMarkDegreeFiveAmbient.lean) for the first symbolic degree-five label. Lean verifies its graph-to-formula step and the contradiction.
