# Reduced H = 42 forces exactly 109 marked edges

This conclusion uses the historical noncolourable reduction. It is conditional on the linked computer-assisted proofs. It does not exclude H = 42 or imply the same count outside this reduced endpoint.

On the 25 active lows A, choose an edge-minimal noncolourable marked witness Q. The [order floor](../critical_transfer/README.md) forces it to span A. By [Joint108](Joint108.md) and the round-three lower bound it contains at least 109 edges. The [111 exclusion](../hall/edge111/Order67Hall111.md) and its predecessors give at most 110 induced marked edges.

At 110, start with [the 588 histograms](../hall/edge110/README.md) at 124095dc99. Run python3 -B Join110.py here. It checks equality of the eight-field keys and original masks, checks mask containment, and takes the bitwise intersection. It assumes the three component proofs and does not regenerate their certificates.

| Cumulative restriction | Rows | Histogram/X pairs |
|---|---:|---:|
| Input | 588 | 16119 |
| [Four bare](../hall/edge110/round4/four_bare/README.md) | 387 | 10254 |
| [Small bare](../hall/edge110/round4/pure/README.md) | 372 | 9588 |
| [Three bare](../hall/edge110/round4/three_bare/README.md) | 0 | 0 |

Every witness is contained in the critical union, which is contained in the induced marked graph. All three have exactly 109 edges and hence coincide, with excess 18. In particular there is just one minimal witness as an edge set. Every induced marked edge is essential. Bare edges are separate.

The next compatibility test can therefore identify each witness degree with the induced marked degree at the same vertex. Ambient internal degree additionally counts incident bare edges. The equality alone gives no exterior realisation.
