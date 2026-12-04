# Rooted coverage pilot for outside topology 250

The zero-mark degree-five branch roots at a five-spoke bare degree-ten high. Its five old high neighbors are independent. For outside topology 250, forty cross-edge bits specify their contacts to the eight outside highs. Sorting the five old masks preserves the rooted graph up to isomorphism. [Rooted relabeling](../../Order67ZeroMarkRootLabel.lean) · [Mask sorting and isomorphisms](../../Order67RootMaskOrbit.lean)

The formula requires high degree at most five, a global independent XII support of width 6–12 with optimistic deficit and shortage at most four, and an independent support meeting one of the seven centered root ranks. Each blocker excludes one sorted image of a listed representative under a checked outside permutation. The native census and SAT model enumeration agree on eight surviving orbits out of 20,707 rooted graphs. The 62 blockers exhaust the screened formula. Lean's LRAT checker accepts the resulting refutation. The graph-to-CNF implication for the emitted formula and the subsequent refinement still need Lean proofs. [Global support theorem](../../Order67ZeroMarkGlobalRank.lean) · [Centered root ranks](../../Order67ZeroMarkPRootRank.lean) · [Receipt](receipt.json)

The [Lean-compiled replay](lean_compiled/README.md) includes the ambient graph-to-formula proof for its own exact CNF and the raw-budget exclusions of all eight represented graphs.

The [complete Lean exclusion](../../Order67RootCoverageGroup250Closed.lean) starts from an ambient graph at topology 250. Its global XII support forces at least four nonempty old masks, each confined to one side of the outside bipartite graph and disjoint from the other masks. Lean checks all 62 such sorted patterns against the representative table. The eight representative graphs then contradict the raw XII budget. [Global structure](../../Order67RootCoverageGroup250Certificate.lean) · [Checked mask partitions](../../Order67RootCoverageGroup250Partitions.lean)

Run from the repository root with Python 3.13.4, PySAT `1.9.dev15`, and Lean `4.33.1`. The optional `--native` argument also compares every surviving orbit with the Rust scanner. Build the library from `Order67FourteenHighMaxTenZeroMarkNoD.rs` using `rustc +1.98.1 -O --crate-type cdylib`. The native case count and scanner revision come from the parent archive. [Generator](../../Order67ZeroMarkDegreeFiveCoveragePilot.py) · [Census manifest](../manifest.json)

```sh
python -B Order67ZeroMarkDegreeFiveCoveragePilot.py coverage-check
lean -j1 --run order67_zero_mark_degree_five_replay/coverage_pilot/CheckCoverage.lean \
  coverage-check/coverage.cnf order67_zero_mark_degree_five_replay/coverage_pilot/coverage.lrat
```

CaDiCaL `2.1.2` produced the binary trace with `cadical -q --lrat coverage.cnf coverage.lrat`. The formula has 3,029 variables and 7,174 clauses.

| Artifact | SHA-256 |
| --- | --- |
| [Generator source](../../Order67ZeroMarkDegreeFiveCoveragePilot.py) | `d6d92401f226330cc432615d2cc5bdc09e006818756d77090c5521d4a8e99935` |
| [Receipt](receipt.json) | `8f31d1d9879d604bb7770723c6bf22caf94332325a3797e72515380991403653` |
| [DIMACS](coverage.cnf) | `f5b707c0c64cb97a24458105ebd8df5b9e5d47e4e45204831e688431e4baeffb` |
| [Binary LRAT](coverage.lrat) | `5c95b4a68e737a6796d2aca37e61910452e39740581758545e8e19646302eafa` |
