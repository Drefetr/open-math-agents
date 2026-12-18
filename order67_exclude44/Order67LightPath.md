# Order 67 · Three light common neighbours

Assume the 23-vertex critical core Q of [the 44-high reduction](Order67Exclude44.md). Call degree-eight vertices light, and give every vertex weight equal to its degree minus eight. For any ten v write sᵥ for the weight of its neighbourhood S, tᵥ for the edge count in S and eᵥ for the edge count on the other twelve vertices R.

**If two nonadjacent tens v,x have exactly three common neighbours and all three are light, then min(tᵥ,tₓ) ≤ 18.** The [two-contact argument](Order67Family37.md) gives the same conclusion for two light common neighbours. These results require no extremal choice of v among all tens.

## The common contacts

Suppose both links have at least 19 edges. Let C be the three common neighbours. They contain an edge by the enlargement theorem and no triangle by K₄-freeness. Label the vertices i,j,k with ij an edge and ik a nonedge. In both links the degrees inside C are therefore (1,d,d−1), where d is 1 or 2.

Enumerate the ten admissible ten-links of size at least 19 and maximum degree at most five. A position of degree five cannot be light. A light position of degree four must admit the [endpoint obstruction](Order67Census.md) against at least one eight-link. At every u in C the positions v,x in the eight-link of u must be nonadjacent. Their degrees are the degrees of u in the two ten-links and their number of common neighbours is the degree of u within C. Test these three numbers against all seven eight-links.

Only one pattern survives, including the signatures defined below. Both tᵥ and tₓ equal 19, d = 2 and the degree vectors in both ten-links are (3,4,3). In particular C is a path with centre j. The graph left on deleting C from either ten-link has the same signature, the sorted list of sorted neighbour-degree lists within the remaining subgraph. This test does not assume that a signature determines an isomorphism class.

## Reduction to eleven positions

Interchange v,x if necessary to make sᵥ ≥ sₓ. Let B be the seven neighbours of x in R and Y the four other vertices of R besides x. Since w(R) = 2eᵥ − 26 − 2tᵥ + sᵥ and w(C) = 0,

    sₓ = w(B) = sᵥ + 2eᵥ − 66 − w(Y).

Thus 2eᵥ − 66 ≤ w(Y) ≤ 8, so eᵥ ≤ 37.

Exchange x for j in S, which keeps that side triangle-free. The vertex j has degree eight and sees v, four positions in S and x. Its remaining two neighbours both lie in B, since j has degree four in the link of x and sees the two other contacts there. They are independent by K₄-freeness at the edge jx. A conflict-free orientation of R minus x would therefore extend by restoring j and then v with no heads, using [the deletion rule](Order67Peeling.md). Consequently R minus x belongs to the published eleven-position exceptions.

Try each exception with at most 30 edges, choosing each possible seven-set B of the required signature. Adjoin x on that set. Require maximum residual degree at most eight, then discard graphs with a removable neighbourhood.

| Residual edges | Before removals | After |
|---|---:|---:|
| ≤ 34 | 0 | 0 |
| 35 | 4 | 4 |
| 36 | 20 | 18 |
| 37 | 27 | 20 |

## Integer charge certificates

Apply the [weighted conflict argument](Order67Balance36.md) to the original split at v. Each of the ten rows is triangle-free with size three through seven. Their total charge is 40 + sᵥ − 2tᵥ = 2 + sᵥ ≤ 13. Rebuild the orientation clauses in lexicographic order. For each of the 42 records, check the nonnegative integer clause weights against every eligible row. Rows of zero charge have zero value. The total weight strictly exceeds thirteen times the largest rounded-up value per charge of any other row. Covering all clauses is impossible.

Run in order67_exclude44 with the same sibling proof directories and assertions enabled.

    python3 -B lightPath.py | cmp lightPath.txt -
    g++ -std=c++17 -O3 verifyPath.cpp -o /tmp/verifyPath
    /tmp/verifyPath

The result is computer-assisted and outside Lean. If v maximises s and breaks ties by minimum e, tᵥ ≥ 19 and x is a ten of residual degree seven, then

    w(Y) ≥ 2eᵥ − 27 − 2tᵥ.

Indeed the non-strict bound with 28 in place of 27 follows from maximality. Equality would force light contacts and sₓ = sᵥ, hence tₓ ≥ tᵥ by the tie rule. This is impossible by the new result.
