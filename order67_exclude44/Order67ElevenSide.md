# Order 67 · No triangle-free eleven-set in the maximum-nine branch

Assume the [44-high hypotheses](Order67Exclude44.md) with maximum degree nine in Q. **Every eleven vertices of Q contain a triangle.** We use the [exclusion of a triangle-free twelve-set](Order67NineLimit.md).

## Choose the sparsest complement

Suppose that some eleven-set A is triangle-free. Choose one minimising the number e of edges in its twelve-vertex complement R. A row is the neighbourhood in R of a member of A. Every row has size at least four since the neighbours within A form an independent set in the owner's link. We use the independent-set bound of the [earlier proof](../order67_exchange45/Order67Exclude45.md). Every row has size at most nine.

Every x in R has contacts in A containing an edge, as otherwise A plus x is a triangle-free twelve-set. Consequently all degrees in R are at most seven. If some contact u of x meets all edges in the contact set, exchanging u and x preserves triangle-freeness of A. For the old row M of u the new complementary edge count is e − d_R(x) + |M| − 1. Hence |M| ≥ d_R(x) + 1.

* A degree-seven x has just two contacts u,w and they are adjacent. Both rows have size at least eight. Since uw has at most four common neighbours, these two rows cover all twelve vertices. But the edges xu and xw each have one common neighbour in A, so each row contains at most three neighbours of x in R. They cannot cover all seven.
* The sum of the row sizes in excess of four is at most 12 · 9 − 2e − 44 = 64 − 2e. If e ≥ 31 the maximum degree in R is at least six. A degree-six vertex has at most three contacts. Their induced graph is triangle-free with an edge, so some contact meets all its edges. Its row size is at least seven, exceeding four by at least three. The total excess would be at most two.

Thus e ≤ 30 and the maximum degree is at most six.

## The twelve-vertex lists

First assume R has no [removable vertex](Order67Peeling.md). The minimum degree is at least three. At 18 edges the cubic orientation argument there applies without change. At 19 through 26 edges the [sparse](Order67Census.md) [orientation censuses](Order67Transfer.md) used only these conditions, K₄-freeness and a maximum degree bound of eight. Their conflict-free orientations work with an arbitrary triangle-free side. At 27 use all 46 representatives in exceptions27.txt before the earlier width-seven row filter.

For 28 through 30 edges the maximum degree is five or six. Use the [rooted census](Order67Layer34.md) at each of these degrees. Its base lists allow all the required links. Indeed each neighbourhood in R is obtained by deleting contacts containing an edge from an admissible link of order eight or nine and maximum degree at most four. The generation also allows links of order ten and edge codegrees up to five. These relaxations are harmless. The only orientation screen before sorting the representatives is the direct one, independent of row width and count.

## If a removal is possible

Delete one removable vertex y. The remaining H has eleven vertices, at most 30 edges and maximum degree at most six. Any conflict-free orientation extends by restoring y. Thus H belongs to the published list of 1,001 exceptions. Applying the edge and degree bounds gives 137 representatives, with counts 1, 4, 21, 42, 36 and 33 at 25 through 30 edges respectively.

For any verified orientation on H, restoring y this way introduces no new possible conflict. Thus every orientation clause must be met by a row restricted to H. These projected rows have sizes three through nine.

## Packing with width nine

In either list let m be the edge count on the positions tested. For the [packing proof](Order67Finish36.md), charge each row its size minus three, permitting masks through **size nine**. There are eleven rows. For R the total charge is at most 12 · 9 − 2m − 33 = 75 − 2m. For H it is at most 11 · 9 − 2m − 33 = 66 − 2m. The latter upper bound ignores edges to y. Therefore a packing above the respective bound gives a contradiction. Position 11 is padded with an isolate in the H inputs only. The verifier recomputes the conflicts on the original masks and checks the enlarged capacities.

| Source | Inputs | After checked packing |
|---|---:|---:|
| Eleven-position projections | 137 | 2 |
| Sparse 27-edge exceptions | 46 | 0 |
| Degree five, 28 through 30 edges | 206 | 0 |
| Degree six, 28 edges | 266 | 0 |
| Degree six, 29 edges | 1,805 | 0 |
| Degree six, 30 edges | 7,765 | 0 |
| **Total** | **10,225** | **2** |

The remaining inputs contain K₃,₃,₃. This is impossible by the degree-at-most-nine part of [the tripartite exclusion](../order67_exclude46/Order67Exclude46.md). The check chooses a triple, a second triple among its common neighbours, then three common neighbours of all six.

## Replay

Run with assertions enabled from order67_exclude44, using Bash, GNU utilities, Python 3.10+ and GCC C++17 supporting 128-bit integers.

    bash replayElevenSide.sh --short
    bash replayElevenSide.sh --census /path/to/d5 /path/to/d6
    bash replayElevenSide.sh

The short run starts at elevenSide.txt. The middle form uses the sorted fast files produced by fastCensus.sh for each degree, covering at least 28 through 30 edges. The full form also regenerates both of those lists. All rely on the prior eleven-vertex exception and sparse censuses. These arguments are computer-assisted and outside Lean.
