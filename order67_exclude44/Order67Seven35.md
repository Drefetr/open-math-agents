# Order 67 · The degree-seven census at 35 edges

Assume the [44-high hypotheses](Order67Exclude44.md) and maximum degree ten in the critical core Q. Choose H maximising neighbouring weight s and breaking ties by minimum residual edge count e. Let R be its twelve nonneighbours and let t count edges in the ten-link.

**At e = 35 the maximum degree in R cannot be seven.** This proof covers both the all-nines and the mixed alternatives at degree seven, including all twelve profiles with t = 16. Together with the [six](Order67Near35.md) and [eight](Order67Eight35.md) exclusions and the [upper bound](Order67Finish36.md), this gives **e ≤ 34 at H**, hence also at a ten minimising e. At an arbitrary ten with e = 35 the maximum residual degree must be seven. The present proof uses H at the packing and weight stages.

## Generating the representatives

Use [the rooted generation](Order67Census.md) with d = 7 and threshold 35. The lower bound on the edges within the seven neighbours is 35 − 7 − 4 · 7 = 0. The contacts contain an edge. Take all projections from links of maximum degree at most five, including both possible core degrees at the root. Use the root ordering, equal-column rule and canonical relabelling of [the previous census](Order67Balance36.md). The largest residual degree is seven, so a vertex of that degree always exists as a root.

The accelerated search in fastHeads.hpp represents each possible directed red edge in a triangle by one bit. Choose an uncovered triangle with few available arcs and try arcs covering many remaining triangles first. On choosing i → j, remove the other outgoing choices at i. For an adjacent tail h distinct from j and not adjacent to j, remove options h → k with k different from i and nonadjacent to i. These choices create a triangle-free conflict. Reject directed red triangles. The pruning strategy affects speed only. At every success the original Screen verifier reconstructs the red graph, checks the triangles and verifies absence of possible conflicts. A failure or a 2,000-node timeout keeps the graph.

| Stage | Remaining |
|---|---:|
| Bases | 105 |
| Completed labellings | 83,700,208 |
| Local checks and root ordering | 22,788,453 |
| After direct orientation | 497,618 |
| Distinct representatives | 240,389 |
| After the first packing order | 64 |
| Second order | 58 |
| Third order | 52 |
| Compatible with at least one H profile | 46 |
| After local transfer | 1 |
| After joint centre tests | 1 |
| After simultaneous contact embeddings and support | **0** |

As a cross-check, a separate run used the older 4,000-node screen before canonicalisation. This produced 3,501,641 representatives. Running the new search on these gave exactly the same ordered list of 240,389.

## Proving the exclusion

The [contact table](Order67Contact35.md) gives 453 H profiles at e = 35, all with P = 40 + s − 2t ≤ 12. Use [the packing argument](Order67Finish36.md) with thirteen clauses. The search in fastPack.hpp permits a bounded number of conflicts and forbids new conflicts inside masks at capacity. The separate checker rebuilds every orientation and verifies the mask inequalities directly. The packed checkpoint contains the 52 graphs for which this search did not certify a contradiction.

Use the induced-link signatures, [weight bounds and centre tests](Order67Transfer.md) against the full list of 453 profiles. At a residual ten use the H weight cap s and the tie rule. A tie requires at least t edges in its own link. No degree-seven vertex is assumed to be a ten. The [joint tests](Order67EdgeCounts36.md) and [whole-tuple support test](Order67Triple36.md) finish the last record. The tied-link test is used only for t = 20. Its internal degree range through seven covers the entire family. The centre tests allow 100,000 search nodes and retain timeouts.

## Replay

From order67_exclude44 with its sibling directories, Python 3.10+, GNU utilities and GCC C++17 supporting 128-bit integers, keep assertions enabled and run

    bash replaySeven35.sh
    bash replaySeven35.sh --short

The second command starts at packedSeven35.txt and checks the final calculation. The first also regenerates and verifies the census and packing. These computer-assisted results are outside Lean.
