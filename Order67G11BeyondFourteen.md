# Order 67 beyond fourteen high vertices

The [first proof](Order67G11Proof.md) defines safe sets, high vertices, the common physical choices and hereditary edge labels. Throughout this note the graph has 67 vertices and is K₄-free. The contradiction hypothesis is that every safe set has size at most 13. As a consequence every vertex has degree at most 13. No rank condition is imposed.

Write d for the degree of a vertex, b for the number of its bare edges, h = d − b, and k for the size of its retained independent set. Let a be the number of its high bare neighbours, i = [b ≥ 6] and y the number of roots retaining this vertex. In the deletion at this vertex, order and high-count budget become

```text
q = 66 − d + k,                 H' ≤ H − i − a.
```

The arguments below all use the same retained set for the contact, deletion and incidence estimates at a root. They keep the term in forbidden edges in every weighted recurrence. Each checked table is turned into a theorem about all labelled graphs in its stated domain. In particular, a child need not itself have come from any particular parent.

## Changes through nineteen highs

| Maximum highs | Main additional step | Strict upper bound on the final score |
|---:|---|---:|
| [15](Order67G11Fifteen.lean) | Sharper link bounds and an ordered incidence count | −7,710 |
| [16](Order67G11Sixteen.lean) | Price each end of a bare edge jointly and account for low vertices meeting high vertices on marked edges | −1,696 |
| [17](Order67G11Seventeen.lean) | Mixed contact estimates and a correction on the active vertices of a critical graph | −22,868 |
| [18](Order67G11Eighteen.lean) | Distinguish the two endpoints of marked edges according to membership in the same active set | −13,035 |
| [19](Order67G11Nineteen.lean) | Clip contacts to heavy vertices and check seven regions for the two population counts | −1,622 |

The scores have different integer scales. A negative bound contradicts a nonnegative sum in each case. The bounds in the table apply to the last branch of the corresponding proof.

* At 15, the sharper lower bounds for the number of link edges at (h,k) = (7,4), (8,5) and (8,4) are 9, 11 and 12. The [order-60 exclusion](Order67G11Fifteen.lean) at safe cap 12 closes the corresponding table to order 59. At 16 the table with budget 15 is used whenever a deletion removes a high vertex. Otherwise the budget-16 table is used. Both top stages use weight 32.
* At 17 the weight is 33. A [mixed estimate](Order67G11MixedLedger.lean) combines the sum of individual contacts with the same sum clipped on the high vertices. The cost assigned to a marked incidence at y depends on the degree of its other endpoint in the chosen link at y. Convexity bounds the sum by the line through the two endpoint costs using the link degree sum. The chosen independent set also gives a [balance](Order67G11CoreBalance.lean) of at least zero for the sum of h+k−y−8 over the active vertices of a critical graph. The [cover bound](Order67G11CoreCover.lean) gives h−k ≥ 4 there. At 18 the [local scores](Order67G11EighteenScans.lean) allow at most h−8 marked neighbours outside the active set for an active vertex.
* At 19, call a vertex **heavy** if b ≥ 11. If X is the heavy count and r is the active count, the [extra terms](Order67G11BandLedger.lean) in the global sum have the form
  `4μ X(X−1) + ν(4r(r−9)−50)`. The first comes from counting pairs of heavy neighbours at a common centre. The second accounts for the marked incidences that stay inside the active set. The [case proof](Order67G11NineteenCases.lean) covers 20 possible values of X and 53 possible values of r, starting at 15. This step needs no stronger order lower bound than 15.

For a good two-colouring of the marked graph, the two comparison graphs are triangle-free with independence at most 13. Their degree sums together give W = ∑(d+b). At 17 and 18 the bound W ≥ 1,272 suffices. The later [degree deficiency comparison](Order67G11NineteenColourDeficiency.lean) uses the actual degree in each comparison. If T₁₂(q) is a proved edge floor at independence cap 12, the sum of

```text
g(x) = 67x − 2x² − 2 T₁₂(66−x)
```

over the degrees x of either comparison is nonnegative by closed-neighbourhood deletion. [The lifted scalar recurrence](Order67G11TriangleLiftCoverage.lean) gives T₁₃(67) ≥ 324. [The subsequent refinement](Order67G11TriangleSevenCoverage.lean) proves T₈(26) ≥ 52 and T₈(27) ≥ 59 and raises the proved floor at (13,67) to 325. These are lower bounds. They make no assertion of attainability.

## Critical graphs and vertex deletions

A [critical graph](Order67G11CoreFacts.lean) Q is a minimal obstruction to a good edge two-colouring inside the marked graph. Its active vertices are its nonisolated vertices. Every active vertex has degree at least eight in Q, so each is low in the original graph. Some vertex has degree at least nine. The [order-twenty proof](Order67G11CoreSizeTwenty.lean) gives at least 20 active vertices and at least 81 edges. It uses a finite decision tree on the small remainder after the neighbourhood of a large vertex is separated off. The [Lean checker](Order67G11CoreSizeNineCheck.lean) and [independent replay](Order67G11CoreSizeNine.py) use the same tree. The correctness of the colouring and relabelling steps is part of the Lean dependency closure.

For a retained vertex set R, let L(R) be the [union of all critical supports](Order67G11Live.lean) contained in R, and let l = |L(R)|. The union shrinks monotonically. It is empty exactly when the remaining marked graph is colourable. Write e for the sum, over vertices of L(R), of the internal marked degree in L(R) minus eight. Thus e ≥ 2 whenever l > 0. The value of e counts excess incidences.

Deleting one vertex of L(R) may remove many vertices from the next live set. Write c for the number lost. The [cut bound](Order67G11CoreCut.lean) and the K₄-free edge bound on the lost set give the following [decreases](Order67G11LiveDrop.lean).

| c | 1 | 2 | 3 to 10 | 11 or more |
|---|---:|---:|---:|---:|
| Minimum decrease of l+e | 9 | 16 | 21 | 19 |

There are two paths. On the first, any live vertex can be chosen. The quantity 4l+9e drops by at least 76. On the second path a chosen vertex has at least two live neighbours with original marked degree eight. Those neighbours can no longer be live once the chosen vertex disappears. Here c ≥ 3 and 5l+4e drops by at least 87. The inequalities come from [the same cut calculation](Order67G11LiveChoice.lean), with different selections.

The last set R on a path admits a good colouring. The [comparison bound](Order67G11ResidualWeight.lean) gives W(R) ≥ 4 T₁₃(|R|), where W(R) uses the inherited bare edges. If the deleted vertex has b′ bare and h′ marked neighbours remaining at that step, the actual loss of W is 4b′+2h′. The estimates below choose a vertex whose loss is large. Both paths start from the same graph. They need not end at the same set R.

## Twenty highs

[The twenty-high theorem](Order67G11Twenty.lean) uses the result at nineteen for the smaller high counts. It applies the [new weighted tables](Order67G11TwentyTables.lean) at the remaining count. For the noncolourable branch write

```text
T = ∑ (h−7)₊,    E = ∑ (h−8)₊,    δ = ∑_{h≥8} (5−b).
```

Here x₊ = max(x,0). Choose one critical Q maximizing g = ∑ h over its active vertices with h ≥ 9. This one choice bounds the mass of every critical support that can arise on a path.

The first path has at least 20 candidates at each step. If g < 140, the second path has at least 20−⌊g/7⌋. Each excluded active vertex in a surviving critical graph has at least seven neighbours counted in its mass. For either lower bound K on the number of candidates, the [deletion estimate](Order67G11RemovalStep.lean) at step p, starting from zero, is

```text
36 − min(20, 4⌊(δ+5p)/K⌋, 2⌊(2δ−E+18p)/K⌋).
```

[Summing along each path](Order67G11RemovalChain.lean) and checking [the possible path lengths and degree sums](Order67G11RemovalBound.lean) gives at least one of the following five inequalities.

```text
30W + 21T       + 3g + 20δ ≥ 38608
14W + 16T + 16E + 4g +  7δ ≥ 18896
18W + 75T       + 4g + 17δ ≥ 27023
                          g ≥ 140
                          T ≥ 78
```

The [physical scores](Order67G11TwentyPhysical.lean) use this same Q to flag the active vertices. A further [contact inequality](Order67G11Star.lean) applies when h = k+1. In that case every triangle through the root uses the unique marked neighbour outside the retained set. [Eleven certificates](Order67G11TwentyCases.lean) cover the 105 pairs of an inequality and a heavy count 0 through 20. Their largest upper bound is −3,371.

## Twenty-one highs

In [the next proof](Order67G11TwentyOne.lean) the active set is the entire initial union A = L(V), with t = |A|. Let u count its vertices with h ≥ 9. Use

```text
E = ∑_{A} (h−8),     T = t+E,     δ = ∑_{A} (5−b),
W* = W − ∑_{h=k+1} (h−3)₊.
```

All these quantities refer to the original graph. Each live vertex is low, so t ≤ 46. The bound t ≥ 20 is sufficient for this proof.

### Paying for the star correction

When h = k+1 and h ≥ 4, the marked neighbourhood is a star. The central spoke is the unique edge from the root in at least two triangles. [The structural lemma](Order67G11StarWidthBase.lean) makes this an intrinsic property and excludes such vertices from the live set. Consequently all of them survive every deletion. On the final colourable set, [recolour all those spokes simultaneously](Order67G11StarWidthPaint.lean). Each comparison retains the central spoke if present and omits the other spokes. The rule on a shared edge is consistent, since its original number of triangle witnesses is the same at either end.

Write D(R) for the sum of the residual marked degrees of those star vertices and S for their set. The two [painted comparisons](Order67G11StarWidth.lean) give

```text
4 T₁₃(|R|) + D(R) ≤ W(R) + 3|S|.
```

A vertex removed from the live set has at least eight live marked neighbours, so the loss of D is at most h′−8. The [price guaranteed](Order67G11LivePayment.lean) for the decrease of W−D becomes

```text
36 − min(20, 4⌊(δ+5p)/K⌋, ⌊(4δ−E+28p)/K⌋).
```

Both estimates hold at the vertex maximizing h′+4b′. This is what allows the minimum in the formula.

### Counting the remaining choices

Use the full live set at each step. For l live vertices, the number of possible choices on the second path is at least

```text
max(l − ⌊(8u+E)/7⌋, ⌈(7l−8u)/12⌉).
```

The [second estimate](Order67G11LiveCount.lean) follows by counting incidences with vertices of original marked degree at least nine. At an unavailable vertex even the excess over eight can be counted on both sides, so only available vertices can add up to five units apiece. The estimate is positive for u ≤ 17.

For a path of length j and a step p > 0, use l ≥ 20 + (j−1−p) on the first path and l ≥ 20 + 3(j−1−p) on the second. The first step uses t itself. If the current energy is below 31, the decrease of at least nine would leave too little energy for any live vertex to remain. In this case [the selection rule](Order67G11PoolChoice.lean) permits all l candidates. In particular the second path can use this improvement at the last step whenever T < 31+19(j−1). [Backward accounting](Order67G11PoolPath.lean) justifies these estimates without requiring the final length to be known when the vertex is chosen.

If T < 78, the first path has length at most seven and the second, when used, at most three. For path lengths one through seven the terminal triangle-free lower bounds are 312, 299, 285, 272, 258, 244 and 234. The [arithmetic scan](Order67G11PoolScan.lean), [proof for every point in a box](Order67G11PoolBoxes.lean) and [application to the two paths](Order67G11PoolBound.lean) give the following alternatives.

```text
18W* + 15T       + 20u + 10δ ≥ 23479
 8W* +  4T + 10E + 12u +  3δ ≥ 10545
10W* + 18T +   E + 16u +  6δ ≥ 13639
10W* + 12T + 16E + 85u + 11δ ≥ 14902
                            T ≥ 78
```

The [independent calculation](Order67G11PoolCheck.py) tests the four nontrivial bounds at 3,783,703 integer cases, including equality in each. The [graph scores](Order67G11TwentyOnePhysical.lean) include the star correction and charge only the vertices of A for T, E, u and δ. [Twelve certificates](Order67G11TwentyOneCases.lean) cover all 110 combinations of a lower bound and a heavy count. The largest upper bound is −2,332.

## Frozen verification through twenty-one highs

The [verification archive](Order67G11TwentyOneVerification.tar.gz) records the Git revision `bdedb6d498364fbd642b2709cbe7f05be0accc2f`. The project build uses Lean 4.33.1. For subsequent targets the build reuses earlier project objects only if their source, import, output and log hashes match. The transitive check of 304 imported modules covers 7,702 declarations. The archive includes the 18 exact endpoint signatures for cutoffs 13 through 21, plus 25 independent arithmetic replay logs. The only axioms reported by the endpoints are `propext`, `Classical.choice` and `Quot.sound`.

```lean
safe_fourteen_of_at_most_twenty_one_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 21) :
    ∃ T, 14 ≤ T.card ∧ Safe G T

transversal_of_at_most_twenty_one_high
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 21) :
    G.cliqueTransversalNumber ≤ 53
```

| File | SHA-256 |
|---|---|
| Archive | `21b7731dda1105506fb12454ca3bd339c7d9c7fec10e12a90302ab7e5e231b1c` |
| manifest.json | `a800bed48b9d4da111eaba329942eab3d4e7c21d129d705b592a2147070139f1` |
| logs/Order67G11Audit.log | `d127dad4a3048021236a027f9c7958560f05cb3897db1c2c12a1266cdf7f3c3b` |

To inspect and replay the archive, use the first command below. For a new Lean build with the same source and library prerequisites as in the [first verification guide](Order67G11Proof.md#reproduction), also run the remaining commands.

```powershell
python -B Order67G11Evidence.py --archive Order67G11TwentyOneVerification.tar.gz --replay
New-Item -ItemType Directory -Force .local/g11-record21
tar -xzf Order67G11TwentyOneVerification.tar.gz -C .local/g11-record21
python -B Order67G11Rebuild.py --revision bdedb6d498364fbd642b2709cbe7f05be0accc2f --target Order67G11Audit --out .local/g11-recheck21 --reductions .local/g11-record21
python -B Order67G11Evidence.py --build .local/g11-recheck21 --archive .local/g11-recheck21.tar.gz --replay
```
