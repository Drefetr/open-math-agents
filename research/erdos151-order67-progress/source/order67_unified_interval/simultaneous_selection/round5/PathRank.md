# Rank after prescribing a path

## Scope

Let Q be a single edge-minimal obstruction to a red/blue edge colouring without a monochromatic triangle. Discard isolates. Assume Q is K₄-free, has maximum degree at most 13, order 26 ≤ n ≤ 31 and excess F = 2|E(Q)| − 8n ≤ 18. Then

    64n ≤ 102F.

In particular F = 16 is impossible throughout this range and F = 18 is impossible at n = 29,30,31. The degree ceiling here follows from the historical host degree bound. All links and degrees in this note concern Q or a specified subgraph of Q.

For a route covered by [RoundTwo](../transition/RoundTwo.md), every original individual witness spans A and has F ≤ E, the union excess. Hence discard the route if 26 ≤ a ≤ 31, E ≤ 18 and 64a > 102E. This works simultaneously for both signs, all X choices and all other refinements. It uses neither equality of the witness and union graphs nor equality of either excess with the induced excess. For n = 26,27,28 and F = 18 the path restriction below is a further necessary condition.

## A prescribed failure

Use the link catalogue and test of [Seeds](../../critical_transfer/round3/Seeds.py) as justified by [Cascade](../../critical_transfer/round3/Cascade.md) and [No14](../transition/No14.md). Only the seeds before any order-specific tests are used. Each degree-eight or degree-nine centre v has a link with its neighbours of degree at least nine marked. A listed path X is an induced path on three positions of the link. No good colouring of Q−v makes both its edges red.

**Claim.** Every such path contains all degree-eight neighbours of v.

Suppose a degree-eight neighbour u lies outside X. In Q−v choose an edge-minimal subgraph H containing the two prescribed red edges and admitting no good colouring with this prescription. Retain the path vertices and the endpoints of the free edges. Put W = V(H) outside X, T = V(Q) outside H, r = |T|. Each w in W has degree at least eight in H and its link admits no bipartition with at most one uncut edge, by the restoration argument of [RoundTwo](../../critical_transfer/RoundTwo.md). Indeed delete its spokes, preserve the prescription, and if such a cut exists put opposite colours on the two sets of spokes, choosing the orientation to avoid a monochromatic triangle at the exceptional edge. The imported seven-position link bound gives the degree assertion. Thus u and v lie in T.

We have |V(H)| ≥ 19. The bounds of [Path17](../../critical_transfer/Path17.md) and [Path18](../../critical_transfer/Path18.md) give this unless H has order 18 and contains a K₃,₃,₃. In that case choose w in this tripartite subgraph outside X missing the middle vertex of X. Indeed the tripartite subgraph has no extra edges by K₄-freeness. The path cannot use up an entire part, so a triangle of that subgraph remains outside X, and the middle vertex misses at least one position on this triangle. This choice avoids the middle-only case, as in [Local](../../critical_transfer/round3/Local.md). Its link contains a K₃,₃. Any further position sees at most one side by triangle-freeness, so at order at most eight one can place all further positions across from their neighbours in the K₃,₃ with at most one uncut edge. Thus w has degree at least nine. Use w as the pivot of Path17. At most eight vertices are left outside w and its neighbourhood. If the path meets that neighbourhood apply the cases of Path17. If the path lies wholly in the remaining positions, use the [inside8 check](../../critical_transfer/inside8.cpp) of Path18, which puts both edges in the same colour, interchanging colours if needed. This also contradicts failure. Consequently r ≤ 11 through n = 30.

For n = 31 use the nine-position test of [Path19](../../critical_transfer/round3/Path19.md) to rule out order 19 as well. Here are the changes needed to its pivot proof. At most two vertices of Q have degree 13. Indeed [TenPrice](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md) gives a nonnegative slack at each vertex, totalling at most 1524·18−760·31 = 3872. A thirteen has slack at least 488+1680·5−104·37−276·13 = 1452. Thus the path positions in H have degree sum at most 12+12+11 = 35 since all lost v. This leaves at most 31 incidences to the sixteen members of W. If all sixteen have degree eight in H, the W-only diamond argument of Path19 applies by free-edge minimality. Each W link then needs at least two path positions, a contradiction. A pivot in W of degree at least nine exists. Apply the nine-position check, padding the remaining graph with isolates if fewer than nine positions remain. The exceptional graphs there have no isolate, so no exceptional row-count argument is needed on a padded graph. When exactly nine positions remain the pivot has degree nine, as required by the exceptional constructions. The check depends only on H, the pivot, and the path. It does not use order 25 of the containing witness. This gives 2 ≤ r ≤ 11 also at n = 31.

## Rank and local prices with the prescription

Write c for the number of H-edges from X to W, f for the number of Q-edges from X to T, and L for the sum of d_H(w)−8 over W. The triangle versus **free** edge incidence matrix of H has independent columns over the reals. Otherwise a nonzero kernel vector gives both signs in every triangle meeting its support. Delete those free edges, use minimality to colour with the prescribed edges still red, and restore the deleted edges by sign. Thus the number of H-triangles is at least the number of free edges, namely 4|W| + (L+c)/2.

Call a vertex light if it belongs to W and has degree eight in H. Treat all other positions, including the three prescribed ones, as heavy. Use the mixed prices of [TenPrice](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md). At each w in W they give

    104 t(w) ≤ 488 + 1680(d_H(w)−8) + signed incident prices,

where t counts incident triangles in H, and each mixed edge has positive price at the light end and negative price at the heavy end. Here is why these local tests still apply.

* Every free edge lies in at least two triangles, since a single triangle allows immediate extension. All link positions at w therefore have link degree at least two. The eight-link list and the light-light codegree and diamond tests apply as in the first section of [Path19](../../critical_transfer/round3/Path19.md). The two-star and four-star restorations change edges only at vertices of W. They start from a colouring with those stars removed, which exists by free-edge minimality.
* In TenPrice the triangle test changes only the centre and two light neighbours, and the pair filter changes the two light stars with the centre deleted. The opposite-end test changes only the centre and one light neighbour. All these vertices are in W. Edges of X can occur among the fixed chords. The lists of all assignments to those chords include the actual prescribed choices. All successful restorations preserve every edge inside X. Thus the same rejection tests apply, including the ten-position case. The direct estimates at larger degrees use only the link cut, link degrees and price table.

Let J(x) be the sum at x in X of the **positive** prices on its edges to light positions. Summing over W cancels the other prices. Adding 104 times the triangle counts at X, then applying the free-edge rank bound, gives

    1524 L ≥ 760|W| + 156c − Σ_X (104t(x) + J(x)).

## Bounding the three path positions

At x in X let i be its degree in the path, k its degree in H, and K its degree in the **induced** graph Q−T. Each prescribed edge participates in an H-triangle. Otherwise colour the underlying graph without prescriptions by minimality of Q, match the other prescribed edge by colour interchange and set the unused edge red. Also, the link at x cannot have a proper bipartition putting all i prescribed positions together. Indeed after deleting its free spokes we could colour the two parts of the star oppositely with the prescribed spokes red. When there are no free spokes at x its prescribed edges cannot participate in triangles. For i = 1 the link must therefore contain an odd cycle, giving k ≥ 5. For i = 2 the two prescribed positions are nonadjacent, and k ≥ 4 since at order at most three they can be placed together.

The function gain(k,i) bounds 104t(x) + J(x) − 156(k−i) from above. For k ≥ 8 use Mantel and the price bound 276. For k ≤ 7 generate all triangle-free graphs by adding a vertex with an independent neighbourhood. Require the first i positions to represent the prescribed spokes, impose the tests above, and require every other position to have degree at least two. For each such other position of degree p ≤ 4 take the largest mixed price at codegree p over heavy common counts from its number of adjacent prescribed positions up to p. Larger p cannot be light by the eight-link bound. This gives the following maxima.

| i | k=4 | k=5 | k=6 | k=7 |
|---|---:|---:|---:|---:|
| 1 | — | 204 | 559 | 1284 |
| 2 | 154 | 376 | 888 | 1382 |

The upper bounds are nondecreasing through K ≤ 12, as checked in the replay. Thus **gain(K,i)** is valid even if H omits edges inside its vertex set. The ceiling 12 uses xv in Q and v in T.

## The omitted set

Put Δ = 8r + 2Σ_T(d_Q−8) − 2|E(Q[T])|. This is the drop in excess on passing from Q to the induced graph Q−T. In particular

    F−Δ ≥ L + Σ_X (K−8).

Indeed passing from H to Q−T can only add incidences at W. Combining this with the rank inequality and |W| = n−r−3 gives

    1524 Δ ≤ 1524 F − 760 n + 760 r
               + Σ_X (760 + gain(K,i) + 1524(8−K)).

Use F ≤ 18, n ≥ max(26,19+r), K ≥ max(8−r,6−i). At r = 2 and T consisting of two degree-eight vertices, at most one K can equal six. Two such positions would both be common degree-eight neighbours of the adjacent degree-eight vertices v,u, contradicting the light diamond test in Q. With a heavier vertex in T, Δ ≥ 16 instead of 14. The checked upper bounds contradict the following lower bounds.

| r | 2 both light | 2 other | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Upper |13|14|17|18|19|19|20|20|20|20|20|
| Lower |14|16|18|24|26|28|28|28|28|26|22|

Through ten use [Deletion](../../active_contacts/Deletion.md) on the individual graph Q. At eleven let h count the vertices of T of degree at least nine in Q. For h ≤ 4 run its same check_drop with target 22. The light graph and common degree bounds in that argument have no order restriction at eleven.

For h ≥ 5 write m = |E(Q[T])|. At a vertex of T with k neighbours and t incident triangles inside T one has k²−t ≥ 11k−40 by Mantel on the link. For a light vertex of Q replace 40 by 38. Indeed the link on the k positions has at most 8,10,12 edges at k = 6,7,8 respectively. At eight this is the seven-link catalogue on eight positions, and at seven one loses at least two edges. At six equality in Mantel would be a K₃,₃, impossible by the cut argument above. The remaining cases follow from Mantel. Summing k² counts the sums of endpoint degrees on internal edges, each at most eleven plus its number of common neighbours in T. Consequently

    22m − 440 + 2(11−h) ≤ Σ_T (k²−t) ≤ 11m.

This contradicts m ≥ 34+h, which would be necessary for Δ < 22. This finishes the proof of the claim.

## Final mixed incidence certificate

Discard any seed with a listed path missing a light neighbour. The 393 and 6,198 seeds become 39 and 431 at degrees eight and nine respectively. Give a mixed edge in Q a new price according to codegree p and number j of common heavy neighbours, starting at j = 0 in each row.

| p | Prices |
|---|---|
| 2 | 0, 0, 8 |
| 3 | 14, 14, 11, 8 |
| 4 | 0, 0, 0, 0, 8 |

Count positively at the light end and negatively at the heavy end. The signed total at degree d is at least 64−102(d−8), by the seed verification at eight and nine and by −14d at higher degrees. The sum is zero, proving 64n ≤ 102F.

## Replay and dependencies

From order67_unified_interval run

    python3 -B simultaneous_selection/round5/PathRank.py

This regenerates the seed file in temporary storage using Python 3.10+ and g++ with assertions. Alternatively pass the unmodified output file of Seeds.py as an argument. The normalized SHA-256 is checked in either case. All arithmetic is integral. The historical link, restoration, path and small graph checks cited above are imported. This replay checks the new arithmetic and seed transfer. The argument is outside Lean.
