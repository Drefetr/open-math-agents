# Order 67 · The first degree exclusion at 35 edges

Assume the [44-high hypotheses](Order67Exclude44.md). Let v be **any** degree-ten vertex of the 23-vertex critical core Q. Write S for its neighbourhood, R for its twelve nonneighbours, e for the number of edges in R, t for those in S and s for the weight of S.

**If e = 35, the maximum degree in R is seven or eight.** No extremal choice is required. The upper bound of eight follows from the [minimum two contacts](Order67Peeling.md). The mean residual degree is 70/12, so it suffices to exclude maximum degree six.

## Generating the degree-six case

If the maximum is six, the sum of deficits from six is exactly two. The only degree lists are eleven sixes and a four, or ten sixes and two fives. Use the generator from [the 36-edge census](Order67Balance36.md), with the target edge count reduced by one. Root at a degree-six position. Its neighbours occur by deleting the contact set, which contains an edge, from a full link. The degree-six base list for 36 remains valid. Its lower bound on the edge count inside the six neighbours is 36 − 6 − 5 · 6 = 0, which excludes nothing.

With n vertices still to insert, an already placed vertex of current degree d contributes at least max(0,6−d−n) to the final deficit. Prune when the sum over placed vertices exceeds two. The earlier root ordering, symmetry breaks, verified direct orientations and comparisons of complete adjacency lists are unchanged.

| Stage | Count |
|---|---:|
| Six-position bases | 38 |
| Completed labellings | 892,892 |
| After neighbourhood, codegree and root checks | 125,847 |
| After the first orientation test | 32,506 |
| Distinct representatives | 14,460 |
| After three direct orders | 3,388 |
| Remaining after packing, first order | 47 |
| Second order | 19 |
| Third order | 16 |
| After weighted certificates | **0** |

## Why nineteen clauses suffice

The 657 arbitrary-ten profiles at 35 in [the contact table](Order67Contact35.md) give total charge P = 40 + s − 2t ≤ 18. In the [unit-weight proof](Order67Finish36.md) change the target to 19 and the graph check to degree sum 70. The separate verifier now uses 32-bit masks for the 19 clauses and a triangle flag. Rows continue to have size three through seven. The retained 16 records are stored in near35.txt.

For each remaining representative enumerate the [orientation clauses](Order67Balance36.md) and verify the integer weights in certNear35.txt against all triangle-free masks. Each positive clause weight is attached to a zero-based index in the sorted list of distinct clauses. For a row, sum the weights of clauses met, counting each at most once. Every zero-charge row has value zero. On other rows let K be the maximum of the row value divided by charge and rounded up. A total weight greater than K times the available charge contradicts covering all clauses.

Fifteen representatives have a certificate against charge 18. For the fourteenth representative in file order use two certificates. The first has total 17,499,999 and K = 1,000,001 for all rows, which excludes P ≤ 17. At P = 18 both remaining profile options have s = 0. All ten row owners therefore have degree eight. Each sees v and at least two neighbours inside S, so row size is at most five. For these rows the second total is 19,825,242 and K = 1,000,000. Linear programming was used to find weights. The replay uses only integer calculations.

## Reproduction

From order67_exclude44 with the earlier sibling proof directories and assertions enabled run

    bash replayNear35.sh
    bash replayNear35.sh --certificates

The first command regenerates the degree-six census and verifies both sets of certificates. The second command checks the final weighted certificates alone. These computer-assisted reductions are outside Lean. The degree-seven and degree-eight branches at 35 are not resolved here.

## Splitting the remaining search at H

For the maximum-weight choice H, the [contact domain](Order67Contact35.md) leaves 453 profiles. When a residual vertex x is a ten of residual degree d in {7,8}, let Y be its 11 − d nonneighbours in R and C its 10 − d contacts in S. The residual weight is 44 − 2t + s. Thus

    sₓ − s = 42 − 2t − w(Y) + w(C).

By maximality, w(Y) ≥ 42 − 2t. At t ≥ 19 equality would force w(C) = 0 and sₓ = s, so tₓ ≥ t by the tie rule. The [light-contact restrictions](Order67LightPath.md) rule this out for either size of C. Therefore the bound increases by one at t ≥ 19. To test each profile, fill Y with the heaviest available positions after removing x. A degree-eight residual vertex has to be a ten. A degree-seven vertex is a nine or ten.

| t | Profiles | Maximum 8 | Maximum 7 with a ten at 7 | Maximum 7 with only nines at 7 |
|---|---:|---:|---:|---:|
| 16 | 12 | 0 | 0 | 12 |
| 17 | 52 | 0 | 21 | 50 |
| 18 | 92 | 46 | 65 | 85 |
| 19 | 137 | 78 | 102 | 126 |
| 20 | 160 | 136 | 136 | 147 |

The columns are necessary-test survivors and may overlap for a numerical profile. The graph cases themselves are disjoint. At t = 16 all degree-seven positions must be nines, so each needs two adjacent contacts. This is a direct target for [the paired exchange test](Order67Paired36.md), without any guess about where a ten sits. In contrast the old theorem forcing a ten of degree seven at 36 cannot be assumed at 35.

    python3 -B branch35.py | cmp branch35.csv -
