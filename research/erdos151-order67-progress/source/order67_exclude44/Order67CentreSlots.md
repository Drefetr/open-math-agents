# Order 67 · Excluding eighteen nines by reversing edges

Under the [44-high hypotheses](Order67Exclude44.md), assume Q has maximum degree nine and exactly eighteen nines. We obtain a contradiction by summing integer inequalities on [marked links](Order67TriangleNine.md).

## Extending the centre count

Fix any nine v. Use the notation of the [centre budget](Order67CentreBudget.md). Its link S has t edges and s nines. The thirteen nonneighbours R have e edges and r eights. Each x in R has a contact set Cₓ in S of size cₓ containing an edge. A centre is a member meeting every edge of Cₓ. Put

    D(v) = 20 − 2t + s = 74 − 2e − r = Σ cₓ − 43.

The earlier budget gives Σ max(0, 4 − cₓ) ≤ 9, so Σ max(0, cₓ − 4) ≤ D(v).

Consider any two distinct x,y in R sharing a centre u, allowing contact sets of every size. Write dₓ,dᵧ for their degrees in R. Since Cₓ minus u is independent in the link at x, the [link bound](../order67_exchange45/Order67Exclude45.md) gives dₓ ≥ 3, and likewise dᵧ ≥ 3. Thus dₓ + dᵧ ≥ e − 29 when e ≤ 35. For e ≥ 36 we have

    dₓ + dᵧ ≥ 18 − r − cₓ − cᵧ ≥ 10 − r − D(v) = 2e − 64 ≥ e − 29.

If (S minus u) plus x,y were triangle-free, v would see only u outside this ten-set. The other twelve positions would span at most e − dₓ − dᵧ + 1 + 6 − 2 ≤ 34 edges, as in the earlier exchange. This contradicts the [twelve-position exclusion](Order67IndependentNine.md).

Thus x and y are adjacent and share a contact w other than u. The edge uw would give a K₄. Since u is a centre for both, w is isolated in both contact sets. Also no vertex can be a centre for three positions, which would form a triangle in its link.

## Counting isolated contacts

For u in S let Zᵤ(v) consist of the neighbours of u outside S and distinct from v that have no neighbour in N(u) ∩ S. In the link at u these are the positions at distance at least three from v, including unreachable positions. Define

    Wᵤ(v) = |Zᵤ(v)| − e(Zᵤ(v)).

The marked-link calculation below checks Wᵤ(v) ≥ 0, including for u of degree eight. We claim that

    Σ_{u in S} Wᵤ(v) ≤ D(v).

Write iₓ and kₓ for the number of isolates and number of centres of Cₓ. Then iₓ ≤ cₓ − 4 + kₓ. Indeed a contact set with just two nonisolated vertices has two centres. With three it has one, by triangle-freeness. With at least four the inequality is immediate.

Every shared centre u gives an edge xy of Z_w(v) for some w by the preceding paragraph. Distinct shared centres give distinct pairs xy. Otherwise two centres of Cₓ must be the endpoints of its only edge, so together with x,y they form a K₄. Hence

    Σ kₓ ≤ 9 + Σ_{u in S} e(Zᵤ(v)).

Since Σ |Zᵤ(v)| = Σ iₓ, subtracting the edge counts gives the claim.

## Reversing edges

For any edge uv let p be its codegree and j the number of nines among its common neighbours. Both are visible in either endpoint's marked link. Consider two classes of edges between nines, class 2 with p = 2 and class 3 with p = j = 3.

For each nine u and class h let Aₕ(u) count incident edges in that class, and Bₕ(u) count those edges uv with Wᵤ(v) positive. Put

    Fₕ(u) = Bₕ(u) − min(D(u), Aₕ(u)).

Then Σ Fₕ(u) ≤ 0 separately for each class. Indeed, count the directed edges from u to v contributing to Bₕ(u) at their receiving endpoints v. There are at most Aₕ(v) at each v, and at most D(v) by the claim and nonnegativity. This argument permits the same budget to be used separately for the two valid inequalities.

## Integer certificate

For each edge between an eight and a nine assign the following cost according to p and j.

| p | j = 0 | j = 1 | j = 2 | j = 3 | j = 4 |
|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 3 | 2 | | |
| 3 | 13 | 13 | 9 | 8 | |
| 4 | 10 | 17 | 16 | 15 | 8 |

Let C(u) be the total cost of such edges incident with u, and t(u) its link edge count. On each marked link we check

    12t(u) ≤  92 + C(u)                              for eights,
    12t(u) ≤ 176 − C(u) + 11 F₂(u) + F₃(u)          for nines.

Use triangleNine.catalog with the additional filters that only five eights exist, and that D ≥ 0 at every nine. There are 388 marked eight-links and 3,843 marked nine-links, with equality in 50 and 27 cases respectively. No graph reconstruction or optimisation solver is needed to verify the inequalities.

The costs cancel in the sum. Thus 12 Σ t(u) ≤ 5 · 92 + 18 · 176 = 3,628. The [rank bound](Order67Exclude44.md) gives 12 Σ t(u) ≥ 12 · 3 · 101 = 3,636, a contradiction.

## Replay

After the marked-link and centre-budget stages run the following from order67_exclude44 with Python assertions enabled.

    python3 -B centreSlots.py

The calculation is outside Lean and uses only integer arithmetic.
