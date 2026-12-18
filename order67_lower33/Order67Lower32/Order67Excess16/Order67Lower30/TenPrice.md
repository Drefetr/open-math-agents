# Critical degree excess from mixed edges

In any edge-minimal noncolourable marked graph Q here, discard isolates and write T for its order and E for the sum of degrees above eight. Then

    760T ≤ 1524E.

For orders 24 through 37 the stronger conclusion is **2E > T**. Hence the even floors are 14 for 24–27, 16 for 28–31, 18 for 32–35 and 20 for 36–37. The last step excludes four equality cases by matching the two ends of each edge.

This is an order-independent extension of the prices in Order67Continue43_05.md. The ten-vertex link estimate below replaces the order-specific centre bound. All tests concern Q, with no saturation or signing assumption.

## Charging triangles

Call degree eight light and greater degree heavy. For a mixed edge let p count common neighbours in Q and let j count heavy ones among them. By the critical link and light-edge results from the project, 2≤p≤4. For a light-light edge the codegree is at most three and at most one common neighbour is light. Price each mixed edge by the following table, in increasing j.

| p | Prices |
|---|---|
| 2 | 70, 77, 44 |
| 3 | 210, 170, 142, 108 |
| 4 | 276, 254, 232, 194, 144 |

Let C be the sum of incident prices at a vertex of degree k and t its number of triangles. The local bounds are

    104t−C ≤ 488       at k=8,
    104t+C ≤ 2168      at k=9,
    104t+C ≤ 3848      at k=10,
    104t+C ≤ 488+1680(k−8)   at k=11,12,13.

For the last row a shortest odd cycle of the link has length s≥5 and every outside position sees at most two cycle positions. Indeed three or more would give an odd gap between consecutive contacts, yielding a shorter odd cycle since each remaining gap has length at least two. Mantel on the remaining positions gives t≤s+2(k−s)+⌊(k−s)²/4⌋. Its maximum gives 26,31,37 at the three orders. With at least two heavy positions charge at most 276(k−2). With one heavy position, its degree in the link is at least two. At each of its light neighbours j≥1, reducing the price bound 276 by at least 22. The total is then at most 276(k−1)−44. With all light positions use t≤2k and charge at most 276k. Each bound is strictly below the price ceiling by more than 72 after adding 104t.

The prices cancel in the sum. Critical rank gives at least |E(Q)| triangles, since a nonzero kernel vector of the triangle against edge matrix would sign its support with both signs in each touched triangle. A good colouring on the other edges would extend to Q, contradicting minimality. Thus 312(4T+E/2)≤488T+1680E, as claimed.

## Finite local test

Run python3 -B TenPrice.py with g++ supporting C++17 and assertions enabled. The checker uses TenLinks.cpp and MaxLink.cpp. The generation of maximal triangle-free graphs is explained in MaxLink.md. Starting at each maximal graph, recursively delete edges. Stop when a cut has fewer than two edges inside its parts or a degree is below two. Further deletion preserves failure. Conversely every admissible link can be completed and recovered along such a deletion path. Identification under isomorphism is exact. This regenerates 7, 61 and 882 possible links of orders eight, nine and ten, respectively. Mark positions occupied by heavy neighbours, subject to the light-edge tests. At degrees eight and nine keep violations of the proposed bounds. At degree ten keep every score at least 3776, covering a slack of up to 72.

| Order | Tested before recolouring | After triangle test | After pair recolouring | After endpoint test |
|---|---:|---:|---:|---:|
| 8 | 93 | 6 | 0 | 0 |
| 9 | 7,654 | 305 | 4 | 0 |
| 10 | 914 | 158 | 0 | 0 |

The projections, triangle test, pair recolouring and endpoint test adapt triangleNine.py, fixedLight.py, caps.py and endpoint44.py at project checkpoint 0fe85737e8555ef74c1e8718314fb8f8fdbcd1bc. Here is why they also apply to degree ten.

Take a triangle vxy with x,y light. Let A,B,C be the outside common groups for vx, xy, vy, pairwise disjoint by K₄-freeness. Delete xy, take a good colouring and freeze the edges outside the three vertices. For each vertex separately, list all assignments to its outside spokes respecting triangles with just that vertex. Project onto the groups AC, AB and BC respectively. Any choice of one string from each family lifts independently. An edge of the triangle may receive any colour except one shared by both spokes at a common position. If the three colour lists are nonempty with both colours in their union, the triangle can be coloured, a contradiction.

For each corner the test tries every colouring of the link after deleting the two distinguished positions. It keeps inclusion-minimal nonempty projected families, since shrinking a family cannot create a successful extension. At x and y use every admissible eight-link and permutation within each group. There are one or two positions in B. Reject the marking if for some light pair every family triple permits extension.

For pair recolouring start with every colouring of the link at v that blocks all assignments to its spokes. This contains all restrictions of good colourings of Q−v. For an adjacent light pair x,y group these restrictions by agreement on edges outside the two stars, keeping the patterns on xy, xA and yC. Freeze the outside edges in an actual colouring of Q−v. Reassign the spokes at x and y independently as in the preceding projection, then try both legal choices on xy. The resulting pattern set Z must lie entirely in the current group and contain the original pattern. For this test keep inclusion-minimal families containing each designated string, so the original pattern is preserved in the corresponding smaller set Z. Remove any pattern unsupported by a contained Z. Repetition never removes an actual restriction.

At ten, the 158 remaining markings have link sizes 16, 19 and 20 with multiplicities 1, 1 and 156. At size 20 the only graph is a five-cycle with each vertex replaced by two independent twins and each edge by all four edges between its parts. These 156 markings include all cases from the test with at most two heavy positions. Each has a light position adjacent to two light twins, verified in the checker. By symmetry any such triple is equivalent, so pair recolouring on these two edges alone suffices. This saves repeating the largest test 156 times.

The final four exceptions at nine fail the endpoint test. For an edge from the centre to a light position with four common neighbours, erase the two endpoints and project each star onto these four positions. Use every possible ordering at the light endpoint. If the edge is blocked for all choices, every pair of projected strings must share both a zero and a one in corresponding positions. The checker finds a light endpoint for which this is impossible in each exception.

## Excluding 2E = T

If 2E≤T≤37 then E≤18 and 760(T−2E)≤4E≤72. Thus equality 2E=T is necessary. Since E is even, there are four orders to check. The total slack in the local price bounds is at most L=1524E−760T=2T. It is exactly L, since even one unit of extra summed link size costs 104. All vertices have degrees eight or nine by the checks above. Exactly T/2 vertices have each degree.

Following the multiset test of checkpoint 05, regenerate the link markings of slack at most L passing the triangle, recolouring and endpoint tests. Record each directed incidence as the opposite degree and the pair (p,j), now defined for all edges. The opposite incidence must point back to the first degree with the same (p,j). Add to each record’s slack the minimum possible opposite slack at every neighbour. The neighbours are distinct. Delete the record if this sum exceeds L or an opposite is unavailable. Iterate to stability.

Within each degree group, identify records with identical slack and incidence multisets. Enumerate multisets of T/2 such records with total slack at most L. Require even multiplicity of every same-class label because both endpoints contribute. On directed same-class incidences the sum of p−j at eights, or j at nines, must be divisible by six. Each triangle with all three degrees equal contributes six. Encode mixed-label counts in base 256, sufficient for at most 162 incidences. Pair the two multisets only with identical mixed counts and combined slack L.

| T | L | Records before / after iteration | Signatures at 8 / 9 | Distinct totals at 8 / 9 | Matched pairs of multisets | Pass endpoint counts |
|---:|---:|---:|---:|---:|---:|---:|
| 24 | 48 | 194 / 64 | 13 / 5 | 549 / 30 | 0 | 0 |
| 28 | 56 | 228 / 66 | 14 / 5 | 895 / 39 | 0 | 0 |
| 32 | 64 | 247 / 67 | 14 / 6 | 1720 / 81 | 6 | 0 |
| 36 | 72 | 270 / 72 | 15 / 7 | 3363 / 172 | 9 | 0 |

For the last column, give the vertices distinct indices, including copies of the same signature. A proposed edge xy with label (p,j) needs j common nines and p−j common eights. For each required class consider a third vertex z distinct from x and y. Each of x and y needs an incidence to that class whose common-neighbour counts allow the opposite endpoint. For example, if y is a nine, the label on xz needs at least one heavy common neighbour. At z both reverse incidences must be present, with multiplicity two if identical.

For each class count the possible indices z and the possible incidence positions at x and at y that occur in at least one such triple. Each of the three counts must meet the required number of common neighbours in the class. Finally, if an incidence occurs m times at x, at least m distinct opposite indices y must pass these tests. The function compatible checks only these necessary conditions. It rejects all fifteen pairs. This proves the strict inequality for a single obstruction.

## Live supports after deletion

Let a live support of size T be the union of the supports of all surviving minimal obstructions, and use the full induced marked graph there. If any witness spans this support, its excess lower bounds the internal excess. Otherwise choose a witness of order s<T. A witness containing an omitted vertex intersects the first since 2·24>37. Its crossing cut has at least eight edges by the project cut theorem. Every vertex off the first witness still has internal degree at least eight. Consequently the full internal excess is at least the excess of the first witness plus eight. Since T−s≤13, this implies both 2e>T and 1524e≥760T. The same proof works afresh at every live child. The order floor used here is the host-specific transfer in Transfer23.md.
