# Closing the 29-high case at internal excess 8 through 30

Assume the completed graph has 29 highs, no safe fourteen-set and no good colouring of the marked graph. The argument uses the columns in [the main proof](../Order67G11LowerFrontier.md) and [the live deletion bound](LiveDeletion.md). All degrees and edge labels refer to the completed graph, including when restricting to fewer vertices. The verifier is [Order67Small29.py](Order67Small29.py).

## Partition and weighted score

Write A for the live set, T for its size and I for the other low vertices. Thus |I|=38−T and 21≤T≤38. Write e for internal live excess and D for the sum of 5−b over A. Put w=d+b, W=Σw and let W′ be the adjusted width in LiveDeletion.md.

Use [weighted deletion](StrongerDeletion.md) with the additional degree-nine test. With θ on bare degrees 10 to 13 equal to 6,16,30,44 and zero elsewhere, the score satisfies

    87W′ − 3Σθ(b) + 3L ≥ 87·1336.

Here L is the weighted loss for the actual T,e,D, matched by the same four equalities as in the main proof. This is mode 3, compiled with ULTRA, WEIGHTED and NINE. In case E alone use mode 4, which adds [the strict cut](Order67StrictCut.md). At each nonterminal step with at least three lost vertices, the drop is at least 16. The starting live size is at most 38 and can only decrease. The code emits extra table rows above this size which are never used. The unweighted deletion columns created during initialisation are discarded.

For y write h=d−b, t for its high bare neighbours, ℓ=b−t, r for its bare neighbours in A and a for its marked neighbours in A. Split the vertex columns over 0≤r≤ℓ and 8[y∈A]≤a≤h, with the live flag named f in the code. Two equalities per group identify the sums of r and a with the corresponding edge incidences. Thus y has r+a neighbours in A and at most ℓ−r+h−a in I, of which exactly ℓ−r are bare.

The following rows strengthen the common model.

* The number u of vertices of A with full marked degree at least nine satisfies 2T≤10u+e. Indeed, if v vertices have internal marked degree at least nine then the other T−v each see at least two of them by LiveEight.two_internal in Order67G11LiveEightDense. The summed result is live_dense_eight in Order67G11LiveEight. Thus 2(T−v)≤8v+e and v≤u. This gives **dense**.
* Three times the number of marked edges within I is at most (38−T)² by the K₄-free Turán bound. This gives **tur**.
* For each pure twelve use 3C≥492+2D₀ from [the pure-degree-twelve argument](Order67Colour29.md). Its proof is independent of colourability. Substituting the upper bound on C gives **priv** at rate (3,2).

## Cross contacts

For a low root v let g(v) be 4(66−d) minus its basic contact floor. In particular g(v)=26 at d=13. For nonadjacent outsiders z let B(v,z) count bare contacts from z into N(v), and U(v,z) count nonisolated vertices of the common neighbourhood. The sum of deficits 4−min(4,2B+U) is at most g(v) over all outsiders, hence also any subset of them. This uses the basic lower bound on the actual capped contact sum at low roots.

Count all ordered pairs with root in A and second vertex in I. Adjacent pairs cost four units each. For nonadjacent pairs pay 2B+U and cover the missing units by g(v). Each intermediary y contributes to B at most (ℓ−r)(r+a) times. A contribution to U requires both incidences at y to be marked, so the corresponding bound is a(h−a). Reversing the root and outsider gives the second inequality below. Sums without a subscript run over all vertices, with parameters at the summand vertex.

    4T(38−T) ≤ Σ [2(ℓ−r)(r+a)+a(h−a)] + Σ_A [4(ℓ−r+h−a)+g]
    4T(38−T) ≤ Σ [2r(ℓ−r+h−a)+a(h−a)] + Σ_I [4(r+a)+g].

These are **ai** and **ia**. For **ai2** and **ia2**, double the U allowance everywhere and use g only for roots of degree below thirteen. To compensate at degree thirteen, add respectively

    2Σ [ℓ>r](r+a)       and       2Σ [r>0](ℓ−r+h−a).

Indeed, saturation of the safe neighbourhood rules out B=U=0 and U can never equal one. Thus 2B+2U suffices except when B=1 and U=0, where two more units are needed. For a fixed root and a fixed unique bare contact y, there is at most one such outsider. Two would be nonadjacent since each is bare to y. Replacing y in the neighbourhood by both outsiders creates neither a bare edge nor a triangle, giving fourteen safe vertices. Hence the number of supplements is at most the number of neighbours of the root with a bare edge to the opposite part. Summing over roots gives the displayed allowances. The [Lean cross-contact lemmas](../Order67G11LowerCross.lean) prove the local supplement bound.

## One further row for e≤14

First keep the weighted score as a constraint. Let P count the set S of pure roots x with b=d≥10. With T unrestricted in 21 through 38, the **max** prices give 1000W<1354000. Since both degree sums in W are even, W≤1352. The **min** prices give −1000P<−14000, hence P≥15. As a separate check the **debt** prices give D<15. Only the first two bounds are needed below.

Every live deletion now leaves a good colouring. Otherwise at least eight units of excess would be lost and at least eight would survive. Deleting further vertices preserves that colouring on the inherited marked edges.

For x in S remove its closed neighbourhood. The order left is n=66−bₓ, between 53 and 56. Each removed edge is incident to exactly one member of N(x), since that neighbourhood is independent. Its weight is two for a bare edge and one for a marked edge. Thus the total width lost is exactly twice the sum of w over N(x). In either of the two comparisons on any colourable remainder, an independent set is safe and can be extended by x. The comparison independence number is at most twelve. The two comparison edge counts sum to half the remaining width.

If rₓ>0 a live vertex has already been removed, so the remaining width is at least 4T₁₂(n). Otherwise all live vertices remain. Delete any one of them, paying at least 16 further units of width from its eight retained marked neighbours in A. The remaining width is at least 4T₁₂(n−1). The [checked floors](Order67LowerOverlap.md) at orders 52 through 56 are 190,201,213,225,237. Consecutive differences are at most 12. In either case

    2 Σ_{y∈N(x)} w_y ≤ W − p_x,    p_x = 4T₁₂(66−bₓ) − 32[rₓ=0].

On summing over x in S, use (P−15)(1352−W)≥0, or PW≤1352P+15W−15·1352. The neighbour sum over all high roots along bare edges equals Σ t_y w_y. Subtract the sum from highs outside S, using the upper bound u_y=b_y+(b_y if pure, otherwise 13) on w_y for this correction. This yields exactly **sum** in the checker.

    15·1352 ≤ Σ_y (15−2t_y)w_y + Σ_{x∈S} (1352−p_x)
              + 2Σ_{x high outside S} Σ_{y bare to x} u_y.

The [Lean pure-root lemmas](../Order67G11LowerPure.lean) check the local arithmetic and the summed inequality from the comparison and population bounds.

## Coverage and integer margins

All ranges include their endpoints. The internal excess is even. A through C use **sum**, D through F require only the earlier rows. The final column bounds the score minus its target at scale 10⁸, including all rounding corrections.

| Certificate | e | T | Upper numerator |
|---|---|---|---:|
| max | 8–14 | 21–38 | −56,693,500,501 |
| min | 8–14 | 21–38 | −30,157,053,033 |
| debt | 8–14 | 21–38 | −144,113,046,377 |
| A | 8–14 | 21–24 | −21,249,577,101 |
| B | 8–14 | 25–28 | −8,402,518,560 |
| C | 8–14 | 29–38 | −79,929,533,803 |
| D | 16–22 | 21–31 | −52,199,526,593 |
| E | 16–22 | 32–38 | −75,266,187,373 |
| F | 24–30 | 21–38 | −2,974,522,624 |

A through F contradict the weighted score in every remaining case. The larger even excesses are covered by the three unweighted certificates in the main proof.
