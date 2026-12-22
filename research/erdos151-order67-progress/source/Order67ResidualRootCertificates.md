# Rooted residue density certificates

For a graph with no four-clique and no independent four-set, Lean proves the following density bounds used in the local nine- and ten-anchor arguments. [Graph-level statements](Order67ResidualRootDensity.lean)

| Order | Lower edge bound | Root degrees examined | Atlas pairs | Crossing-width vectors |
| ---: | ---: | ---: | ---: | ---: |
| 12 | 26 | 3 and 4 | 54 | 9 |
| 13 | 33 | 4 | 18 | 28 |
| 14 | 39 | 5 | 27 | 6 |
| 14 | 41 | 5 | 27 | 256 |
| 15 | 47 | 6 | 45 | 20 |
| 15 | 48 | 6 | 45 | 139 |
| 15 | 49 | 6 | 45 | 440 |
| 15 | 50 | 6 | 45 | 1,124 |
| 16 | 60 | 7 | 27 | 527 |

The atlas counts at order 12 cover the degree-four root. The degree-three argument uses the eight nonneighbors and ordinary degree sums. The order-14 and order-15 bounds of 39 and 47 suffice for the ten-anchor profile theorem. [Degree-three argument](Order67ResidualDensityTwelveThree.lean) · [Profile arithmetic](Order67TenAnchorProfiles.lean)

The stronger order-15 bound checks 19, 119 and one width vectors at complementary nonneighbor atlas indices 211, 215 and 243 respectively. The 215 checks build in six separate Lean modules to keep the kernel reductions within the workstation memory limit. This bound supplies Walker's count for nine-anchor residues at orders 25 through 28. [Stronger cut coverage](Order67ResidualRootCutCoverageStronger.lean) · [Density theorem](Order67ResidualRootDensityStronger.lean) · [Walker count and edge floors](Order67NineAnchorLargeDensity.lean)

At a minimum-degree root, the root neighborhood and the complement of the nonneighbor graph are triangle-free. The absence of four-cliques and independent four-sets in the original graph bounds independence in both triangle-free graphs. Lean assigns each side a representative from its triangle-free atlas. The root degree and both induced edge counts determine the remaining crossing-edge budget. [Atlas restrictions](Order67ResidualDensityRootAtlas.lean) · [Root-side labeling](Order67ResidualRootAtlasLabels.lean) · [Exact edge partition](Order67ResidualRootBudget.lean)

Each row records the cross-neighbors of one root neighbor. Its width must meet the minimum-degree requirement. The common misses of a nonadjacent pair of root neighbors form a clique, so their combined row widths are at least the size of the nonneighbor side minus three. Lean enumerates all vectors meeting these necessary bounds and the available crossing budget. For each vector the certificate selects rows whose clique and independence constraints have no simultaneous completion. The packed lookup tables are verified against the graph-derived pair tests. [Graph-to-cut projection](Order67ResidualDensityTwelveFourRootProjection.lean) · [Width search and soundness](Order67ResidualRootWidths.lean) · [Packed tables](Order67ResidualRootPairTables.lean)

The Python generator takes the checked atlas data and emits the selected row sets. `python -B Order67ResidualRootCertificates.py --check` compares the generated sources with the checkout. Lean checks the tables and each finite exclusion with kernel reduction. The graph-level theorem composes the finite exclusions with the labeling and degree arguments. [Generator](Order67ResidualRootCertificates.py) · [Atlas coverage](Order67TriangleFreeAtlasEightComplete.lean) · [Combined cut coverage](Order67ResidualRootCutCoverage.lean)

An independent triple of root neighbors must meet every nonneighbor of the root. Lean projects this condition from an actual cut and checks selected triples together with the pair constraints. The checker can reorder the remaining rows by the number of surviving masks. For a large check, separate proofs can exclude buckets of first-row masks, with a coverage proof linking them to the full domain. [Physical triple constraint](Order67ResidualRootTriplePhysical.lean) · [Width checker and bucket coverage](Order67ResidualRootTripleWidths.lean) · [Checked width domains](Order67ResidualRootPackedWidthOptions.lean)

The order-15 bound of 49 excludes exactly 48 edges. The 440 crossing-width profiles reduce to 215 selected-row witnesses, 16 of which use independent triples. `python -B Order67ResidualTripleDensityCertificates.py --order 15 --check` reproduces the emitted source files. The Lean proofs compile on 4.33.1 with `-j1 -s 65536`. The bound supplies the last premise in Walker's calculation at order 24. [Graph reduction](Order67ResidualFifteenTripleModel.lean) · [Checked density theorem](Order67ResidualFifteenTripleCertificate.lean) · [Order-24 theorem](Order67NineAnchorDensityTwentyFourCertified.lean)

The order-14 bound of 41 excludes 39 and 40 edges. The 256 crossing-width profiles reduce to 132 witnesses, 25 of which use independent triples. `python -B Order67ResidualTripleDensityCertificates.py --order 14 --check` reproduces the emitted sources. This bound supplies the nonneighbor density in the order-21 and order-22 calculations. [Fourteen-vertex theorem](Order67ResidualFourteenTripleCertificate.lean) · [Order-21 calculation](Order67FourFiveSparseMiddleDensity.lean) · [Order-22 calculation](Order67FourFiveDensityTwentyTwo.lean)

The order-15 bound of 50 excludes exactly 49 edges. Relabeling the six root neighbors groups the 1,124 width profiles into 386 orbits. Existing checked witnesses cover 179 orbits, and the generator supplies 169 additional witnesses. Lean checks the witness index and relabeling used for each width profile. `python -B Order67ResidualTripleDensityCertificates.py --order 15 --edge-limit 49 --check` regenerates and checks the sources. [Relabeling proof](Order67ResidualRootOrbit.lean) · [Graph theorem](Order67ResidualFifteenFortyNineTripleCertificate.lean)

The order-16 bound of 60 excludes at most 59 edges by reducing to a root of degree seven. The replay manifest records all 27 atlas pairs, 527 width profiles, and 160 checked witnesses. The bundle contains the pinned Lean sources, the source hashes and audit, and the portable emitters for the individual witness checks and the two bucket replacements. [Order-16 replay](order67_residual_sixteen_replay/README.md)

## The order-18 minimum for $(4,5)$ graphs

A graph on 18 vertices with no four-clique and no independent five-set has at least 50 edges, and a checked graph attains 50. The previous lower bound of 49 reduces the proof to excluding exactly 49 edges. The root argument leaves two exterior densities, 26 and 27 edges. Checked rooted-cut certificates rule out both. The 26-edge replay covers 280 projections across eight exterior labels, with its exact sources and hashes in the replay archive. [Exact minimum](Order67FourFiveEighteenExactMinimum.lean) · [26-edge replay](order67_eighteen_edge49_far26_replay/README.md) · [27-edge exclusion](Order67FourFiveEighteenEdge49Far27Verified.lean)

The exact minimum directly gives the effective floor of 52 for a nine-anchor set with an 18-vertex residue. The packing upper bound of 49 edges at effective sum at most 51 contradicts the 50-edge minimum for that residue. [Checked residue corollary](Order67FourFiveEighteenExactMinimum.lean)
