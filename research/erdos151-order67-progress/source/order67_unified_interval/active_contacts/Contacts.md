# Active-root contact identities

## Scope and notation

Work in a reduced noncolourable host as in the [middle audit](../integration/MiddleAudit.md). A signing puts both signs in every touched triangle. It misses every minimal noncolourable graph by restricting and colouring the remaining proper subgraph. Removing the negative edges turns positive edges bare, so a destroyed triangle leaves a bare edge and safety is preserved in the required direction. Iterate, then saturate pairs with no common neighbour by bare edges. This preserves all critical graphs. Bare degrees and H may rise. The saturated host has diameter two and degrees from six to thirteen. The upper bound follows because every neighbourhood is safe. No nonempty signing remains.

Let R be the union of all minimal noncolourable graphs, A its support and O its complement. Put a=|A|, k=degree in R (zero outside A), w=2b+h, and use the project input k≥8 on A. Write ε=k−8 on A, zero elsewhere, E=Σ ε and S₂=Σ ε(ε−1). Let p(y), q(y) count bare and marked neighbours in A, respectively. Set r=q−k. Use i for the number of marked AA edges outside R and c for the number of marked AO edges. Thus Σ_A r=2i and Σ_O r=c. The induced marked excess e is E+2i. In particular D=e+c+Σ_A(13−d).

Let m and T be the numbers of marked edges and triangles and use subscripts R for counts internal to R. Set ρ=T_R−m_R. Write J,X₁,Y,Z for the counts of AAA triangles outside R and of AAO, AOO, OOO triangles, in that order. Here outside R means at least one edge outside R.

## The two path orientations

Use the [doubled floor](../../Order67G11StrongContact.lean) L(d,b) and [contact objects](../../Order67Generalisation12ContactObjects.lean). Write Λ(v) for the sum of λ(v,x)=min(4,2B+U) over x outside the closed neighbourhood. B counts bare edges from x into N(v). U counts common neighbours nonisolated in the graph on the common neighbourhood. Thus Λ(v)≥L(v).

For v–y–x with distinct endpoints, a bare final edge gives two units. A bare first edge followed by a marked edge gives zero, since y must be isolated in the common graph. Two marked edges give one possible unit. Subtract one for adjacent endpoints, then one for each remaining isolated middle. Endpoint adjacency here is precisely a triangle. The residual is 2B+U. Subtract K(v,x)=(2B+U−4)₊ to recover λ. Denote total isolated marked paths by I and total clipping by K, with subscript A for active roots.

Consequently the unclipped all-root sum before these subtractions is Σ[2b(b−1)+(w−1)h]. There are exactly six oriented closures per triangle. It follows that

    Σ [2b(d−1)+h(h−4)−L] = 6(T−m) + I + K + Σ(Λ−L) ≥ 0.

For active roots the initial sum is exactly Σ[2p(b−1)+(w−1)q]. In particular, before any estimate the middle receives the actual number of starting incidences. Subtract 6T_R+6J+4X₁+2Y closures.

## Recovering the earlier bound

Full column rank follows by signing the support of a nonzero kernel vector, separately in the host and R. In particular T_R≥m_R. At a positive marked star a bipartite link component would give a kernel vector on the corresponding spokes. Hence h≥5 there by triangle-freeness, w≤21 and w−1≤20. The 6m_R closures subtract three per critical orientation on average. The r orientations have total multiplicity Σ_A(h−k). The bare contribution is

    16 Σ_A b + B⁺ − B⁻,
    B⁺ = 2Σ (b−9)₊ p,     B⁻ = 2Σ (9−b)₊ p.

Dropping B⁻, using B⁺≤2Σ b(b−9)₊ and bounding the other marked orientations by twenty proves the stated ΣV≥0. The elementary profile bound

    16b+(w−4)k+20(h−k)−L ≤ 6−11ε

is checked in contacts.py. Thus 11E≤6a+B⁺≤6a+26X for X=Σ(b−9)₊. No rank assumption on an arbitrary induced marked subgraph has been used.

## Exact recovery of losses

Rank restricted to the i columns gives J+X₁≥i. Including the crossing columns gives J+X₁+Y≥i+c. Twice the sum, plus 2J, proves

    Δ = 6J+4X₁+2Y−4i−2c ≥ 0.

This prices the two classes of columns simultaneously. An individual extra edge need not have two closures. Define

    F(v)=6−11ε−16b−(w−4)k−18(h−k)+L   on A, zero elsewhere.
    F=Σ F(v),     M=Σ (21−w)r.

Since Σr=2i+c=Σ_A(h−k), rearranging the active-root identity gives exactly

    11E + F + B⁻ + M + 6ρ + Δ + I_A + K_A + Σ_A(Λ−L) = 6a+B⁺.     (1)

All terms after 11E on the left are nonnegative. In fact F≥S₂+6(2i+c) by the local check, and M≥8i since an active with r>0 has h≥9. By [triangle rank](Rank.md), ρ=0 requires

    6a ≤ 5n₉+12n₁₀+19n₁₁+26n₁₂+35n₁₃ ≤ 5a+(7/2)S₂

for critical degree counts n. Thus S₂+6ρ≥6 at all orders here. In particular F+M+6ρ+Δ ≥ 6+6c+20i. This also identifies the equality obstruction when the critical matrix is square.

## Charging isolated paths by the link at their middle

The preceding estimate forgets how many unclosed marked paths are available. In the marked link at y a path v–y–x survives precisely when v and x are at distance two. They must be nonadjacent, and their common neighbour in the link is exactly a second common neighbour of v and x adjacent to y.

**Link lemma.** At an active y the number of unordered pairs at distance two is at most

    binom(h,2) − ceil(3h/2).

The link contains the critical link of y in some minimal core. No bipartition of that critical link misses at most one edge by the project's critical-link result (Critical.not_near). This property persists on adding vertices and edges. Complete the ambient link to a maximal triangle-free graph. Old distance-two pairs remain nonedges. It suffices to prove at least 3h/2 edges in the completion.

Every nonadjacent pair now has a common neighbour. An isolated vertex is impossible and a leaf would force a spanning star. Minimum degree three suffices. For degree two take the two neighbours x,z of that vertex. They are nonadjacent. All other vertices see at least one of x,z. Call the exclusive groups of x and z of sizes l and t, and the shared group of size s. Each exclusive group is independent and the shared group has no edges to any of the three groups. Each exclusive pair across groups is adjacent, since it has no possible common neighbour. If l≤1, deleting at most one edge from x to its exclusive group makes the graph bipartite. Similarly t≥2. The edge count is

    2s+l+t+lt = 2h−5+(l−1)(t−1) ≥ 2h−4 ≥ 3h/2

since h≥8. This proves the lemma.

Let C_y count the closures and isolated paths among ordered marked pairs at y **starting in A**. At an active middle, at most (h−q)(h−1) lost orientations could start outside A. Also each critical first edge has two triangles in a witness and the others at least one. At an inactive middle of marked degree five the link is C₅. Thus C_y≥D_y where

    D_y = max(2k+r, 3h+[h odd]−(h−q)(h−1))     on A,
          (1+[h=5])q                            on O.

The pointwise inequality in contacts.py is

    F(y)+(21−w)r+D_y−3k−2r ≥ ε+12r [y in A].                       (2)

On O this follows from h≥5 when q>0. On A the following minima over all b,h,q of the left side less 12r also give a short independent check.

| k | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|
| Minimum | 0 | 1 | 2 | 7 | 12 | 21 |

Summing the C_y gives 6T_R+6J+4X₁+2Y+I_A. Therefore (2) charges the very same terms as the earlier rank estimate, and we take their maximum. Combining with (1) gives

    11E + max(E+24i, 6+6c+20i) + B⁻ + K_A + Σ_A(Λ−L) ≤ 6a+B⁺.      (3)

This forces at least E units of loss before counting a single bare loss. At each b≤8 incidence another two are lost, at b≤5 another eight, and an internal bare edge costs at least sixteen. In particular the loss is at least fourteen by [strict density](../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md) and the [order floor](../critical_transfer/README.md).

## Realised pure contributions

Let P={b≥10}, let N_j count bare degree j, and let u count bare edges from A to inactive lows. Apply [PureClipping.md](PureClipping.md) to (3). Its argument uses only clipping from A to P and internal bare loss. We may retain either marked bound and all other bare losses. In particular

    11E + max(E+24i, 6+6c+20i) + 8u
        ≤ 6a + 10N₁₀+16N₁₁+16N₁₂+8N₁₃.                            (4)

The incidence version in that proof can replace the four caps. The same internal bare losses cannot also be charged in (4). For a cut retaining the internal edges, use (3) with the unspent clipping rules of [Coefficients.md](Coefficients.md).
