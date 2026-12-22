# Triangle-free twelve-sets in sparse order-seventeen Ramsey graphs

A `(4,5)` graph on seventeen vertices with at most 42 edges cannot have a triangle-free induced graph on twelve vertices. Each of the five outside vertices has at least four neighbors in the twelve-set, since nine nonneighbors would contain an independent four by (R(3,4)=9). The outside five contain at least one edge. Thus the triangle-free twelve-set has at most 21 edges. [Physical edge budget](../Order67FourFiveSeventeenTriangleFreeTwelvePhysical.lean)

The twelve-vertex atlas proof selects a degree-three root. Its three neighbors are independent, and its eight nonneighbors have one of three checked labels. The exact rooted search covers every admissible cut. The isomorphism witnesses identify 228 labeled assignments with three graphs up to isomorphism, two at 21 edges and one at 20 edges. Their graph6 codes also occur in McKay's catalogue. [Atlas reduction](../Order67TriangleFreeTwelveLowAtlasPhysical.lean) · [McKay's order-twelve catalogue](https://users.cecs.anu.edu.au/~bdm/data/r35_12.g6)

The graph on the five outside vertices then has one or two edges. The cut has five rows of width four, with room for a single width-five row when the two sides have twenty and one edges respectively. In each row, every independent four in the twelve-set must meet the crossing neighborhood. The pair tests enforce the four-clique and independent-five exclusions. The final test rules out independent five-sets with three or four vertices on the five-vertex side. Lean checks all ten possible cuts, and the edge budget handles the four additional atlas pairs with 21 edges on one side and two on the other. [Width reduction](../Order67FourFiveSeventeenTriangleFreeTwelveWidths.lean) · [Cut predicates](../Order67FourFiveSeventeenTriangleFreeTwelveSearch.lean) · [Graph integration](../Order67FourFiveSeventeenTriangleFreeTwelveClosure.lean)

## Replay

Use Lean 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, and mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`. Both generators were checked with Python 3.13.4. From the repository root, regenerate the exact Lean sources with these commands.

```sh
python -B Order67TriangleFreeTwelveLowAtlasCertificates.py triangle-free-twelve-rebuild --batch 48
python -B Order67FourFiveSeventeenTriangleFreeTwelveCertificates.py order-seventeen-cut-rebuild --bucket-size 4
```

Each `plan.json` gives the build order, toolchain pins, case inventory, and SHA-256 hashes of the generated modules. The associated source hashes normalize line endings to LF. The emitted Lean files use LF line endings, with byte hashes recorded for that form. In the `extension` manifest, the two whole-search evaluations, eight bucketed checks, and four exclusions by the edge budget are recorded per case.

Compile the repository imports with their output directories on `LEAN_PATH`. Compile each generated directory in the order given by its `plan.json`, using the generated directory as Lean's `--root`. The Windows replay used `lean -j1 --tstack=262144` for the generated finite checks. Include the output directory on `LEAN_PATH` and compile `Order67NineAnchorSeventeenFiftyTwo.lean` with its imports. The entry points are `triangle_free_twelve_low_atlas`, `four_five_seventeen_le_42_no_triangle_free_twelve`, and `nine_anchor_seventeen_effective_ge_52`. [Final theorem](../Order67NineAnchorSeventeenFiftyTwo.lean)
