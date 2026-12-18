# Deletion tests with the actual active incidences

These rows couple the degree profiles of middle vertices to deletion costs. They work for the initial union R, with inherited bare and marked labels in the comparison step. Use the embedded order floor 24, the [order-24 excess floor 20](../critical_transfer/Frontier.md) and [strict density at larger orders](../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md). Other imported inputs are identified below.

## How many active vertices can a witness omit?

Suppose 24 ≤ a ≤ 34. For an arbitrary subset S of s ≤ 10 active vertices, write t for the number with k ≥ 9, r = s−t and m for the number of edges in R[S]. Define excess on every vertex set as twice its induced edge count in R minus eight times its order. The excess drop on removing S is

    8s + 2 Σ_S (k−8) − 2m ≥ 8s + 2t − 2m.

The following lower bounds hold even if S is unrelated to any deletion process.

| s | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|--:|--:|--:|--:|--:|--:|--:|--:|--:|---:|
| Turán bound alone | 8 | 14 | 18 | 22 | 24 | 24 | 24 | 22 | 18 | 14 |
| New drop bound | 8 | 14 | 18 | 24 | 26 | 28 | 28 | 28 | 28 | 26 |

Call the r vertices with k = 8 light and the other t heavy in this calculation. This designation is separate from ambient high status. We use three critical-link facts also used in the earlier deletion research. No edge joining two critical eights has two common critical eights (`Critical.no_all_light_diamond`). An edge joining critical eights has at most three common neighbours in the critical graph (`Eight.lowcap` and the eight-link maximum degree, as used in `order67_lower/Order67StrictCut.md`). No bipartition of a critical link leaves at most one uncut edge (`Critical.not_near`). Every critical witness containing a light vertex contains all its incident R-edges by minimum degree eight. The same holds at each light neighbour, so all three facts apply to the configurations below.

* The light graph has at most L(r) edges, where L(3) = 3 and L(r) = floor(r²/4) otherwise. If it has no triangle this is Mantel's bound. If it contains a triangle, every other light vertex sees at most one vertex of the triangle. Removing the three leaves the induction bound r + L(r−3) ≤ L(r).
* For a fixed nonempty set P of one, two or three heavies, the light vertices seeing every member of P induce maximum degree at most 5−|P|. Otherwise take a light centre with 6−|P| such light neighbours. A witness containing the centre has all edges from these neighbours to P. Its eight-link contains a complete bipartite graph on six positions with both sides nonempty. Triangle-freeness makes each remaining position see at most one side. Place it opposite that side, leaving only the possible edge between the two remaining positions uncut. This contradicts the critical-link condition.

* When |P| = 2, improve the common light degree cap from three to two. If a light centre had three such light neighbours, its eight-link in the witness would contain a complete bipartite graph with those three light positions and the two positions of P. Place the remaining three positions across from their neighbours in this bipartition as above. Triangle-freeness permits at most two edges among the three positions. Both must exist and be uncut, so these three form a path on one side. Flipping any single path vertex would give at most one uncut edge unless each end has at least one neighbour among the five original positions and the middle has at least two. This needs four incidences, all in the same original part. The two positions of P already see three each and have degree at most four by the six-position biclique argument. The three light positions already see two each and have degree at most three by the light edge bound. Neither part has room.
* For r ≥ 7 equality in L(r) requires a balanced complete bipartite graph. The triangle case above is strict so Mantel equality applies. If two heavies have more than max(4,ceil(r/2)) common lights, these lights would occupy both parts with at least three in one part, contradicting the improved cap. If t = 1 and the sole heavy sees all r ≥ 8 lights, equality in L(r) forces its degree to be at least r+3. In fact a witness through one light contains the whole connected light graph and every spoke to this heavy. The heavy link contains the complete bipartite graph on these r positions and cannot have at most two extra positions by the same cut argument. Thus either the light graph loses an edge from L(r) or the heavy contributes at least one extra unit of degree beyond nine. Either way the drop increases by at least two.

The function `check_drop` verifies the table by bounding m. For each s,t it first tests the smaller of floor(s²/3) and L(r)+rt+floor(t²/3). Whenever this fails, t ≤ 5. Try each graph on these t positions with at most floor(t²/3) edges. Assign each light vertex its mask of heavy neighbours, excluding masks containing a triangle. Try all multisets by nonincreasing mask size in a fixed order. Prune only when the largest remaining masks, L(r) and the heavy edges together cannot reach the required m.

Two lights cannot be adjacent if their masks share an edge. At a light vertex retain all other candidates. For each P in its mask, at most 4, 2, 2 neighbours can have masks containing P when |P| is 1, 2, 3 respectively. This bounds each light degree. Bound the light edge count by half the sum of these degree bounds and by L(r). For each P also count internal edges among lights seeing P by the maximum degree there, then add the degree bounds of all remaining lights. Together with actual heavy and mixed edge counts these tests check the new drop on 26,251 remaining assignments. No generation of critical graphs is needed.

If a critical witness omits S and spans A outside S, the induced excess on the latter set is at least the witness excess. Therefore

    E ≥ DROP[s] + (20 if a−s = 24 else 2(floor((a−s)/4)+1)).

Take s₀ to be the largest permitted positive s, or zero if none qualifies. Put j = s₀+1. **Every j-subset of A hits every witness.** In particular the thresholds E ≤ 20, 26, 30, 36, 38, 40 allow deletion of any one, two, three, four, five, six active vertices respectively, or fewer if the order restriction intervenes. Every singleton works at a = 24, and at a = 25 with E ≤ 26. For a specific proposed deletion T of smaller size one can retest all s ≥ |T|, replacing DROP[s] by the larger of it and 8s + 2 Σ_T(k−8) − 2 floor(s²/3). Every light R-neighbour of T outside T must also be omitted by a witness missing T. Count such vertices when imposing the minimum s.

## Averaging the two comparisons

Take any j at least the guaranteed deletion size and at most eleven. Delete a j-subset of A. The inherited marked graph is colourable by minimality of critical witnesses. Adding the inherited bare edges to each colour separately gives two triangle-free graphs on n = 67−j vertices with independence number at most 13. Independent sets are safe since every triangle has an edge of each colour. The colourings for different deletions may differ.

Use the order-indexed edge floors T₁₂ from `order67_three/prev/prev/base/Verify.py` for triangle-free graphs of independence number at most twelve, the same external comparison input as in Order67Fourteen. Define

    f(i) = 2(i² + T₁₂(n−1−i)) − ni,
    φ(w) = min { f(i)+f(l) | i+l = w, 0 ≤ i,l ≤ 13 }.

In either comparison the sum of f over the degrees is nonpositive. Indeed deleting the closed neighbourhood of a vertex of degree i removes the sum of the degrees of its neighbours since the neighbourhood is independent. The remaining graph has independence cap twelve. Sum this inequality over the vertices. The two degrees at a surviving vertex sum to its residual w = 2b+h. Hence the sum of φ over residual widths is nonpositive. The replay verifies that φ is decreasing and convex for all these n.

At vertex u write z = [u in A], p = number of bare neighbours in A, q = number of marked neighbours in A including R, w = 2b+h before the deletion. Sum over all j-subsets of A. A vertex survives exactly when the subset avoids it. Choosing B bare and M marked neighbours for deletion leaves residual width w−2B−M. Thus the sum over all vertices of the following exact integer coefficient is nonnegative.

    − Σ_{B,M} C(p,B) C(q,M) C(a−z−p−q,j−B−M) φ(w−2B−M).

Use `exact(a,j,z,w,p,q)` on profiles split by p,q. Here C denotes binomial coefficients. On unsplit profiles use `linear(a,j,z,w)`, returning the three coefficients of the count, the bare incidences from A and the marked incidences from A. Put Δᵢ(w) = φ(w−i)−φ(w). Convexity bounds the cost of several simultaneous losses from below by the sum of the separate costs. The resulting nonnegative row is the sum over all vertices of

    −(a−1)(a−jz) φ(w)
    −j (a−1−(j−1)z) [p Δ₂(w) + q Δ₁(w)].

The factors count all subsets avoiding u and those also containing a particular neighbour, scaled by a(a−1)/C(a,j). For j=1 the formulas agree after scaling. The replay checks the comparison on 103,092 local entries, strict on 78,657. These counts concern coefficients, not excluded graphs. Use `python3 -B deletion_rows.py` with assertions enabled. The proof and the numerical replay are outside Lean.
