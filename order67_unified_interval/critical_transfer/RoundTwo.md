# Embedded critical witnesses have order at least 25

**Theorem.** Suppose G is K₄-free on 67 vertices with no safe fourteen-set and 33 ≤ H ≤ 43. A safe set contains no ambient bare edge and no triangle, and a high vertex has at least six bare neighbours. With the historical computer-assisted inputs of [the transfer](README.md) and [Order24](Order24.md), every edge-minimal subgraph Q of the marked graph admitting no red/blue edge colouring without monochromatic triangles has at least **25 nonisolated vertices**.

In particular **43 highs are impossible in the noncolourable branch**. All vertices of a minimal obstruction have at least eight marked neighbours and total degree at most thirteen, so they are original lows. At H=43 only 24 lows exist. This argument gives no exclusion of a host with a good colouring.

## Interface for Agents 2 and 6

* Everywhere in the indicated interval set the minimum embedded order to 25. In the noncolourable case the critical union R has support A of size a with 25 ≤ a ≤ 67−H, hence H ≤ 42. This holds before signing. Signing and saturation preserve R.
* Every induced restriction retaining at most **24 original lows** admits a good colouring of its inherited marked edges. Otherwise it contains an edge-minimal obstruction of the original marked graph. Deleting any **43−H lows** suffices. For a support of order q, the exterior together with any t of the support vertices admits a common good colouring if t ≤ H+q−43. This is a fresh existence assertion for each choice.
* The bounds apply separately to every witness. At a=25 all minimal supports span A, so deleting any active vertex suffices. When a>25, a proper subset may support a witness. Keep the edges of Q, the union R, all induced marked edges on A, and all edges of G[A] distinct. Recompute any deletion prices that use the old order floor.
* [Order25.lean](Order25.lean) proves preservation of forced omissions, the two simultaneous caps, survival of realised labels in the iteration and the order, endpoint and deletion implications. The graph-to-state construction below and emptiness of the finite list are hypotheses of the Lean result.

## Coverage of the catalogue

All degrees, edges, links and common neighbours in the following proof are in Q. Earlier results exclude orders below 24. Suppose Q has order 24. The [frontier](Frontier.md) uses maximum degree ten, triangle incidence rank and the strict triangle bound. With M edges, f tens, b=2(M−96−f) nines and 24−b−f eights, the entire remaining table is eliminated.

| M | E_Q = 2M−192 | f | Populations | Ten profiles | Compatible extensions, a=24 | Compatible extensions, a>24 |
|---:|---:|---|---:|---:|---:|---:|
|106|20|1–7|7|151|0|0|
|107|22|1–10|10|371|0|0|
|108|24|4–9|6|330|0|0|

The proof uses an **enlarged domain**. Pool every labelled link passing the tests in [TenPrecolour](TenPrecolour.md) at M=108, before population, ten-profile, possible-maximum, price or reverse-incidence filters. These are 163,443 rows from patterns.cpp. Support can come from any of them, even across different degree populations. Using 108 relaxes all the new bounds below as well. Hence failure in this pool rules out every entry of [frontier.csv](frontier.csv). The computation does not require the final prices or strictness argument of round one.

## 1. What a failed prescription must retain

A link is the graph induced by a vertex's neighbours. Let X be triangle-free and prescribe all its edges blue. For a failure of extension choose W inclusion-minimal outside X such that the prescription fails on X ∪ W. Every vertex of W has degree at least eight in the union. More precisely its link there has **at least two uncut edges in every bipartition**. Otherwise colour after deleting that vertex and give opposite colours to the spokes of the two parts, choosing the orientation opposite the colour of the sole uncut edge if present. This also proves the degree bound by the degree-seven extension lemma of [Sender](Sender.md). The condition of admitting a cut with at most one uncut edge persists on induced subgraphs.

**The exceptional ten-position graph J is impossible.** By the small-complement argument of TenPrecolour, at most ten vertices in W require exactly ten, forming an independent triple joined to a K₃,₃ with one edge subdivided. Each of the six originals in that bipartite graph has degree ten in X ∪ W, hence in Q. Pick an original away from the subdivided edge. In its link three ten positions on the opposite side have the independent triple as common neighbours. Both checkers rule this out on the entire input before using the conclusion. Across the 93,939 ten rows there are 36,033 triples of ten positions. None has three common positions.

Thus |W|≥11. At equality every member of W sees an edge of X. Otherwise move it into X, strengthening the blue prescription on a triangle-free set and leaving a failure with at most ten outside. Consequently there are at least 22 contacts into X. Also |X|≥5 and X spans at least four edges by the five-colour constructions in TenPrecolour.

## 2. Directed implications and local closure

For adjacent v,x put v → x if the link of x after deleting position v admits a cut leaving at most one uncut edge. The two directions are independent. In any minimal failure as above, if v is absent and x is outside the prescription then x must be absent too. In particular every edge into an eight has this direction.

At v let S=N(v) and U be the nonneighbours excluding v. The labelled link gives all incoming directions directly. Append to its row a mask O of outgoing directions. Enumerate every O containing the eights. One and the same mask must serve every prescription and every opposite endpoint.

For any region B ⊆ S define Cᵥ(B) by starting with O ∩ B and repeatedly adding a nine in B with one neighbour already added or a ten with two. If v is absent and B is outside a prescription, every position added is absent in its minimal failure. The seed uses the cut condition. Later additions have lost v and enough further neighbours to have degree at most seven. This argument works in any deletion order.

Enumerate inclusion-minimal X ⊆ S such that **every** link colouring blue on the edges of X permits the spokes at v. These prescriptions fail on Q−v or we could colour Q. Set Z=Cᵥ(S ∖ X), z=|Z|. Ignore tests with z=0. All of Z must be omitted. Enlarge the prescribed set to X′=S ∖ Z, still prescribing blue. It contains X, and again there is a minimal failure. The very same sequence forces Z to be omitted since no position of Z was added to X. For this new prescription W ⊆ U.

## 3. A cap for each omitted neighbour

Write n=|S|, t for the link edge count, s for the sum of degrees minus eight on S, and use the following upper bounds from degree counting.

    e(U) ≤ e = 108−8n+t−s
    weight(U) ≤ B = 24−(n−8)−s

The exact values are obtained by replacing 108 and 24 with M and 2M−192. Let C=e(Z,U) be the sum of degree minus one minus link degree over Z. Put c=e(X′,U)=7n+s−2t−C.

Every vertex in U has a neighbour there or, after deleting it, one can copy v. Take δ=1 as a lower bound on minimum degree in U. At n=10 let D₀=28+s−2t. Use the residual results of checkpoints 10 and 11 in the [order-24 audit](Order24.md).

* The sum over U of the positive parts of the contact count into S minus four is at most D₀. Thus δ can be raised to at least 4−D₀. Any r positions of U have degree sum in U at least 4r−D₀.
* If e≤35, raise δ to at least three. Checkpoint 10 requires at least 36 edges with a removable vertex. A vertex of degree at most two is removable since its neighbours induce an independent set or a spanning star.

For r omitted vertices in U write K=⌊r²/3⌋. At least P edges cross to retained vertices of U and at least L edges of U meet an omission, where the terms involving D₀ are used only at tens.

    P = max(0, rδ−2K, 4r−D₀−2K)
    L = max(⌈rδ/2⌉, rδ−r(r−1)/2, 4r−D₀−K)

This follows by summing omitted degrees and using the K₄-free Turán bound internally. The retained vertices can lose at most their weight in neighbours. Hence

    C + P ≤ B + rz.                                                   (1)

At most rz contacts from Z can end on omitted positions. The other contacts and the P crossing edges are distinct losses.

For the enlarged prescription try r=0,…,12−n. With w=23−n−r require (1) and

    8w ≤ 2(e−L)+c.                                                    (2)

At w=11 require c≥22 and X′ of size at least five with at least four edges. If no r works, discard the state. Otherwise take the largest admissible r as a cap for every x in Z.

For an original X of size three, X induces a path. A prescription of at most one edge could be extended by criticality and colour interchange. By [Path18](Path18.md), using the inherited exclusion of K₃,₃,₃, at least nineteen vertices remain. Thus for this original prescription (1) must hold for some r with r+z≤4. Use 4−z as a second cap. **The two values of r need not agree.** This extra test is dispensable, as verified below.

For each position x of S take the minimum of its caps, defaulting to ten when none applies. Denote it by capᵥ(x). Raising M to 108 increases both e and B, can only weaken δ, and leaves the contact counts and D₀ unchanged.

## 4. The reverse link supplies a lower bound

For an edge vx use the row at x to compute

    Bₓ(v) = N(x) ∖ (N(v) ∪ {v})
    needₓ(v) = |Cₓ(Bₓ(v))|.

In the link at x, remove position v and all its link neighbours. The remaining positions are exactly the neighbours of x in U. Suppose a prescription at v forced x into Z. The whole region Bₓ(v) lies outside both prescriptions. Since x is absent in each minimal failure, the cut implications out of x force the seed in this region. Every subsequent nine or ten placed by the closure has lost x and enough additional neighbours to have degree below eight. Thus each of the needₓ(v) distinct vertices belongs to the omitted part of U, **for every test that entered the cap**. This proves

    needₓ(v) ≤ capᵥ(x),        needᵥ(x) ≤ capₓ(v).                    (3)

The default cap ten makes these inequalities automatic when no test applies. The closure uses edges among several neighbours of x at once. Matching only the two endpoint degrees and their common-neighbour counts would miss these further deletions.

A reverse incidence must also exchange the endpoint degrees, exchange the incoming and outgoing bits, and give the same three counts of common neighbours of degrees 8, 9 and 10. In each synchronous round retain a state exactly when every incidence has some reverse state satisfying all these conditions and (3). The choices may differ across incidences. Every actual graph supplies simultaneous choices at all vertices. Induction therefore preserves every realised state.

| Round | Labelled rows | States at eights | At nines | At tens | Total |
|---:|---:|---:|---:|---:|---:|
|0|87,157|285,438|871,723|212,068|1,369,229|
|1|30,085|11,440|32,075|4,354|47,869|
|2|4,339|3,787|3,828|370|7,985|
|3|1,699|1,570|1,503|355|3,428|
|4|765|540|552|342|1,434|
|5|242|89|85|332|506|
|6|103|34|14|105|153|
|7|9|7|7|1|15|
|8|1|7|0|0|7|
|9|0|0|0|0|0|

The empty list contradicts the existence of Q. The proof requires no assumption that an inactive low is pure, that the critical union is minimal, or that the exterior has exactly 43 highs.

## 5. Ambient consequences

There is no attainable minimum of E, D or boundary consumption for any of these populations in either case. The feasible sets are empty. For independent lower bounds **before** applying the contradiction, see [the marked crossing calculation](EmbeddedCut.md). It uses [Boundary24](../inactive_recurrence/Boundary24.md), private-group coverage, the no-all-light-diamond theorem and the integrated ceiling at 33 highs for the last support size.

Write C for the support of Q, S=A ∖ C, s=|S| and w for the number of edges in R[C] outside Q. Let i count induced marked edges on A outside R, m the marked crossings of A and u the unused degree on A. Then

    E = E_Q + 2w + t + h,      D = E + 2i + m + u,

where t counts edges of R from S into C and h is the sum of critical degree excess on S. In case A (s=0), before exclusion E_Q ≤ E ≤ E+2i ≤ 24. Equality of supports alone need not imply equality of edge sets. In the reduced host [Contacts](../active_contacts/Contacts.md) yields F+M_loss+6ρ+Δ ≥ 2f+6+6m+20i, since S₂≥2f even in R and ρ≥1 by Boundary24. Here M_loss denotes the M term in Contacts. In case B (s>0), add the following lower bounds to E_Q+2w to bound both E and D.

| s | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| t+h at least |8|14|18|24|26|28|28|30|28|
| t at least |8|14|18|23|25|26|27|26|23|

The supplemental cut already excludes 108 ambient edges on C for s>0. For s=10, a=34 forces H=33, and the combined E≤24 contradicts E≥20+80−66. The order-24 contradiction in Sections 1–4 precedes any test against the pure degree counts, independent five, clipping, rank charges on noncritical edges or aggregate exterior projections. It applies with all of those extra restrictions, without needing a simultaneous extremiser of separate projection bounds.

## Reproduction and scope

From this directory, use Bash, GNU utilities, C++17 with assertions enabled, Python 3.11+ and NumPy for the earlier independent replay. The second command regenerates the original 852-profile table. The third is the new exclusion. The fourth checks the supplementary boundary certificates and a larger input.

    bash replay.sh
    bash replayTen.sh
    bash replay25.sh
    bash replayExtra25.sh
    lean Order25.lean

[Cascade.cpp](Cascade.cpp) enumerates spoke words, closes over submasks of free colours and records the largest cap offered at each reverse budget. [Audit25.cpp](Audit25.cpp) branches on successive link-edge colours with a bit set of remaining spoke assignments, uses simultaneous deletion waves and stores sets of offered caps by exact need followed by prefix unions. Both require exhaustion and compare all rounds to [Cascade.txt](Cascade.txt). They share the historical labelled input, regenerated by patterns.cpp and checked independently by crosscheck.py in replayTen.sh. File hashing and counts guard against missing data. No optimisation solver is needed.

**Independent check without the prescribed path results.** In scratch copies replayExtra25.sh removes the path test from patterns.cpp and both support checks. It retains the enlarged blue prescription and the ten-position exception test on the larger input. Both implementations then exclude all 212,701 labelled rows, with 2,650,894 initial states and none after ten rounds. See [Larger.txt](Larger.txt). This proof can start at the transferred order-24 degree and edge bounds and the local masks through 44ThreeHeavy, bypassing Path17, Path18 and the subsequent population pruning. It still uses the older head census, residual results and inherited local exclusions.

These are computer-assisted mathematical implications under the historical graph and census inputs, including those catalogued separately in Order24.md. The order-43 continuation through 44ThreeHeavy is referenced by checkpoint number in that audit. The replays here do not regenerate all historical graph enumerations or SAT proofs. Lean 4.33.1 checks the abstract propagation and transfer implications only.
