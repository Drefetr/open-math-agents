# The colourable case at thirty high vertices

## Result

Let the original graph be K₄-free of order 67, with no safe fourteen-set and exactly thirty vertices of bare degree at least six. Suppose its marked graph admits a good two-colouring. For **every** such colouring the never-minority conflict graph has independence number at most seven. By the classical Ramsey bound R(3,8) = 28 it therefore has at most 27 vertices. These are necessary conditions. The colourable branch remains open.

Use the spare completion of Order67G11LowerFrontier.md. One can add a bare edge between two nonadjacent high vertices having no common neighbour until no such pair remains. This creates no triangles, preserves the high set, preserves every original marked or bare designation and cannot enlarge a safe set. The marked graph, its colourings and all conflict graphs are identical before and after this step. No signing or deletion of original marked edges is part of the completion.

Write w = d + b and W = Σ w. All degrees and widths below refer to this completion. Then W is even and at most 1,382. The upper bound also holds in the original graph, since each added bare edge increases W by four. For a good colouring, let j be any size of an independent family in its never-minority conflict graph. The width of the completion must satisfy the following bounds.

| j | Minimum W | Verified upper numerator at the preceding even width |
|---:|---:|---:|
| 0 | 1,358 | −5,768,827,586 |
| 1 | 1,362 | −2,017,171,078 |
| 2 | 1,364 | −5,719,718,075 |
| 3 | 1,368 | −2,096,602,959 |
| 4 | 1,370 | −5,599,187,899 |
| 5 | 1,374 | −1,895,059,900 |
| 6 | 1,376 | −5,672,452,335 |
| 7 | 1,380 | −2,905,138,902 |
| 8 | 1,384, impossible | −1,608,341,084 |

The bound for eight also excludes every larger independent family by taking a subset. Without the external R(3,8) input, the inductive Ramsey bound of Order67Colour29.md still gives at most 35 never-minority edges. Neither Ramsey input is used by the width certificates.

## A width charge at each low or pure root

Use the same maximal triangle-free completion of each marked link as the contact system. At a root x let d, b, h = d − b, t and k count its neighbours, bare neighbours, marked neighbours, high bare neighbours and maximum independent set size in this completed link. Choose such an independent set A of size k and put U = N(x) ∖ A. Keep the vertices outside {x} ∪ U. Their number is n = 66 − d + k.

In each colour, the surviving comparison contains every surviving original bare edge and all surviving marked edges of that colour. It is triangle-free. An independent set in it is safe, since every original triangle contains an edge of each colour. The set extends safely by x since its only possible neighbours of x are in A, all marked at x and pairwise nonadjacent. Thus each comparison has independence number at most twelve and at least T₁₂(n) edges.

Count bare edges with weight two and marked edges with weight one. Let e be the number of edges induced by U. Each is marked because x witnesses a triangle. Only the k edges from x to A are removed without meeting U, and each has weight one. The exact surviving width therefore gives

    4 T₁₂(n) ≤ W − 2 Σ_{y∈U} w(y) + 2e − 2k.

For h positive, put δ = 1 + floor((h−2)/k). By the common link bounds, the completed link has minimum degree at least δ and maximum degree at most k. All induced edges in U lie among the h−k unretained marked neighbours. Mantel's theorem and the degree sum over these neighbours give

    e ≤ E = min(floor((h−k)²/4), floor(k(h−k−δ)/2)).

Indeed at least kδ edges of the completed link join A to the unretained neighbours. When h = 0 set E = 0.

For an upper bound W ≤ B, give each y a reference width r(y), equal to 24 at highs and 18 at lows. Set g(y) = max(0, r(y) − w(y)). Each bare neighbour of x contributes at least r(y) − g(y). Each unretained marked neighbour contributes at least 18 − max(0, 18 − w(y)). Hence x requires total neighbour savings at least

    L_B(x) = max(0, ceil((4 T₁₂(n) + 36d − 34k + 12t − 2E − B)/2)).

Sum first over all lows. A vertex y can supply g(y) once for each of its b_y−t_y low bare neighbours. It can supply max(0,18−w(y)) at most h_y times via marked edges. Sum separately over all pure highs. They use only bare neighbours, so each y supplies at most t_y copies of g(y). The resulting two inequalities are

    Σ_{x low} L_B(x) ≤ Σ_y ((b_y−t_y) g(y) + h_y max(0, 18−w(y))),
    Σ_{x pure high} L_B(x) ≤ Σ_y t_y g(y).

These give the low_gain and pure_gain rows. There is no requirement that an individual neighbour pay only once across distinct roots. Both inequalities use the original two comparisons before any conflict deletion.

## Deficiency and integer certificates

Use the H = 30 colour system of Order67Lower.py with the extra pure-twelve inequality 3C ≥ 492 + 2D₀ of Order67Colour29.md §2. The first certificate maximises W without the new rows and proves W − 1,386 < 0, with corrected numerator −27,594,809. Hence W ≤ 1,384. Insert the new rows with B = 1,384, also imposing W ≤ B. The next certificate proves W − 1,384 < 0, with corrected numerator −54,069,667. Evenness gives W ≤ 1,382.

The never-minority conflict graph and its deletion argument are those of Order67Colour29.md §1. Two never-minority edges conflict when they occur in one triangle. The graph is triangle-free by K₄-freeness and uniqueness of the minority in a triangle. Delete j independent never-minority edges. Each triangle retains both colours, so both comparisons still have independence number at most thirteen. Their degrees p, q satisfy b ≤ p,q ≤ d and p+q ≤ w. When h > 0, a triangle through the vertex retains at least one incident edge, so p+q > 2b. Summed over vertices, w−p−q totals 2j.

Put f(i) = 2(i² + T₁₂(66−i)) − 67i and

    s(d,b) = −min { f(p)+f(q) − 55(w−p−q) }

over the local degree conditions above. Summed deficiency in the two comparisons gives Σ s ≥ 110j. This argument works with any nonnegative multiplier because the minimum retains the full range of possible deletions. For each row of the table the certificate assumes W ≤ B, where B is two below the displayed minimum, includes both savings inequalities at B and gives a strictly negative upper numerator for Σ s − 110j. Every numerator uses scale 10⁸ and includes the integer rounding correction of the common verifier.

## Replay

Use the same checkout that supplies Order67G11LowerFrontier.md and its order67_lower directory. Place Order67Colour30.py and Order67Colour30Prices.json together. Run with Python assertions enabled.

    ORDER67_LOWER=/path/to/order67_lower python3 -B Order67Colour30.py

If both files are placed in order67_lower, omit the environment variable. All eleven certificates check all 15,591 columns individually. Only the optional --fit mode needs SciPy. The script imports the existing profile, contact and comparison code via Order67Lower.py and the floor updates from Order67Colour29.py. It checks scalar propagation against the same inputs as the latter. The mathematical graph reductions, common contact and rounding bounds, and verified comparison-floor inputs are those of Order67G11LowerFrontier.md, Order67Colour29.md, Order67LowerFloors.md and Order67LowerOverlap.md. Replay Order67LowerOverlap.py separately for its finite input checks. This is a computer-assisted cut conditional on those inputs, with no new Lean formalisation.

## Additional local test for a future search

At a pure root x the set S = N(x) is independent. Write M,T for the numbers of marked edges and triangles, and τ_y for the actual number of triangles at y. Deleting the closed neighbourhood removes exactly Σ_{y∈S} h_y marked edges and Σ_{y∈S} τ_y triangles. No triangle or marked edge is counted twice. Keep the original colour on surviving marked edges even when all their triangles disappear. The remaining never-minority conflict graph has at least

    M − T + Σ_{y∈S} (τ_y − h_y)

vertices. If it has an independent family of size i, the same retained-colour argument at independence cap twelve yields

    4 T₁₂(66−d_x) + 2i ≤ W − 2 Σ_{y∈S} w(y).

This test is independent of the eleven certificates. It can use actual counts from a candidate graph. Substituting upper bounds for τ_y inside its lower bound would be invalid.
