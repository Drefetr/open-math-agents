# Order 28 at H = 39 requires at least 127 individual edges

**H39-M126.** Let Q be any edge-minimal noncolourable subgraph of the inherited marked graph, on 28 nonisolated vertices, under the reduced H = 39 hypotheses in the [H39 index](../README.md). Then M = e(Q) ≥ 127. This is a computer-assisted result outside Lean.

The certificate comes from [H38 Step126](../../H38/overlap/Step126.md), introduced at revision 5111316. We explain why it transfers, give the needed local arguments and check the integer prices both with the imported implementation and with separate small- and large-link searches. Run the main H39 replay, which supplies the prerequisites and calls `python3 -B Lower/Replay.py CACHE` from H39. CACHE contains the hash-checked seeds and catalogue.

## Scope

All degrees, links and triangles here are in Q. By [Step125](../Step125.md) it remains to exclude M=126. By [Span](../Span.md), the seven-position extension, the exterior cap at thirteen and its all-light contradiction give 8 ≤ d ≤ 12. Q uses only lows, hence all 28. All 39 exterior vertices are high and have at most seven incident marked edges, so their inherited marked graph is colourable. Thus the exterior has exactly the size and colouring used by H38 Step126. That argument needed a colouring also when one of the exterior vertices was low. Its proof uses no lower bound on the number of such lows.

Write w=d−8, and call degrees 8, ≥9 and ≥10 light, heavy and large respectively. At a root x let H be its link of size d, t its number of edges, and s the sum of w on H. The exterior caps for d=8 through 12 are 17,17,17,16,8. At eleven also include an extra unit per eleven and two per twelve in s before applying the cap. These are verified by the H39 replay with the same 39 exterior positions. Edge codegrees are at least two and at most d−4 at either endpoint. The triangle count T is at least 127 by [H39-T128](../Cycle.md). We have

    Σ w = 252−224 = 28,     n₈ = n₁₀ + 2n₁₁ + 3n₁₂.

The calculation uses the equivalent total-excess identity, without assuming a light exists. In particular, the case n₈=0 has all vertices of degree nine and is included. The [separate regular-case check](../Light/README.md) also excludes it directly. No triangle-extension or adjacent-light bound specific to another order is used.

## The boundary at 67

Use [Boundary63](../Boundary63.md) as a ledger dependency here. In a K₄-free graph F on at most 23 vertices with a failed all-blue prescription on triangle-free X of size at most 13, this gives e(F) ≥ 63 + e(F[X]). In fact e(F) ≥ 67. Move a vertex outside X into X whenever its neighbours there are independent, preserving failure. The ten-position extension forbids reaching ten or fewer vertices outside X, so the enlarged set still has size at most thirteen. At termination every outside vertex sees an edge inside the enlarged set. If there are at most three such edges, the enlarged set is bipartite. Label each outside vertex by an edge it sees. Each label class is independent by K₄-freeness. The two inside classes and at most three outside classes give a proper five-colouring. Colour its class pairs by a blue five-cycle including the inside pair and a red complementary cycle. Pullback contradicts failure. Hence apply Boundary63 to the enlargement containing at least four edges.

For v in H let g(v) denote its neighbours in H and Xᵥ its neighbours outside the closed star. Use the induced minimal failure on deleting v with Xᵥ prescribed, as in [Step124](../Step124.md). Every remaining unprescribed vertex has a strong link. Whenever x and z⊆H containing v are missing, F=Q−x−z contains that failure. Require

    e(F) = 126−d−Σ over z of (7+w)+e(z) ≥ 67.

Indeed |Xᵥ|≤9. For |z|≥4, F has at most 23 vertices. For smaller z even the crude loss bound 12+3·11 suffices. When |z|≥4 also require the 63-edge boundary on the prescription enlarged by g(v) outside z, of total size at most eleven. Its prescribed edge count uses the 2, 6 and 10 lower bounds in [the two-start proof](../Step125.md). At all sizes apply the eleven-outside test. The induced count here is an identity in Q and does not refer to the host quantity I.

## Large roots and very few heavy positions

At d≥10 full closure, where x and H are missing, is impossible. The outside graph would have at most

    126−8d−s+t ≤ 126−6d−s/2 ≤ 66

edges by summing link degrees at most 4+w at each position. The 67 bound applies to this outside graph. Here is a direct check of the restriction on the number q of heavy positions used in both large-root programs. The link H has minimum degree two, no triangle and an odd cycle. Missing a position forces each adjacent light missing. At a surviving x of residual degree eight, the forced light positions in its remaining link induce maximum degree one by the diamond argument in [Span](../Span.md). With at most one other position this precludes a cycle of length five or more, leaving a bipartite graph contrary to strength.

* If q=0, start in a component containing an odd cycle. The whole component disappears, leaving at most seven neighbours of x. Hence x goes too, giving full closure.
* If q=1, start at the heavy position. It has at least two light neighbours which are independent. Another light must disappear by minimum degree two. This leaves x at most eight positions, all light. Again full closure follows.
* If q=2 and z is a nine, start at the other heavy v. At least two lights disappear. Otherwise v and its only light neighbour each need z as another neighbour, a triangle in H. If three or more lights disappear, at most eight positions with at most one heavy remain. If precisely two lights disappear, v either sees both or sees one and z. In the former case both lights need z as another neighbour. In the latter the light missing v needs z as well, since a third light touching it would also have disappeared. Thus z loses at least two neighbours and also disappears, again leaving at most eight positions. Therefore x disappears. All lights are then gone and z cannot remain since it loses x and its link neighbours. This contradicts the impossibility of full closure. So when q=2 both heavies must be large.

For the remaining masks use [Step126](../../H38/overlap/Step126.md) and the [independent large search](Large.md).

## Small-root audit

Use the original [8/9 seeds](../../../critical_transfer/round3/Seeds.py), containing the link, heavy mask and forced large positions. We use no further restriction from the forced paths recorded in the seeds. The inherited hypotheses for the small-link restorations are those of [Step124](../Step124.md), comprising a K₄-free individual edge-minimal witness and degree at least eight. The two-star and diamond restorations on a minimal failure only change edges touching unprescribed vertices. At degree nine a centre surviving the removal of one position must retain the other eight, with a strong link. Test all such positions for degree loss and apply the degree-eight neighbour conditions to those forced down to eight. In the reverse supply test only common neighbours are guaranteed unprescribed. At degree eight every position starts a failure where x is absent.

The [independent checker](Small.cpp) iterates weights in descending position order. It first computes the local score with every available supply and no demand. If already negative, it needs no further test. For the remaining stars compute for each start v the greatest possible retained set Rᵥ under the degree rule alone. Start with all heavy positions except v, simultaneously discarding each i with at least w(i) link neighbours outside the set until stable. Its complement is the forced missing set. This method also computes the largest retained set compatible with an additional tentative omission, by peeling again after that omission.

For the [common-remainder test](../../H38/overlap/Step126.md#a-common-remainder-with-retained-positions), let z=H minus Rᵥ, |z|≥4. Take all starts in z with Rᵢ⊆Rᵥ. All these starts fail in the same F=Q−x−z. Only their forced sets are compared. We make no assumption of coincident final failures. If F has 67+b edges for 0≤b≤2, the imported argument gives a minimum of

    max(0, ceil((8|F|−2e(F)−6b)/(8−r)))

deficient vertices after the common low-degree removals, with r=5 if the starts span an edge and r=4 otherwise. The independent implementation checks directly that this many are possible at each start, in its number of prescribed positions and neighbour-weight budget, and that the necessary degree fits twelve. This reverses the upper bound on deficient counts in the original program.

For each start, apply the two-start inequalities on the retained set and each tentative further omission. An impossible tentative loss forces the tested position to survive this start. Store **every** such implication and repeat until stable. This retains potentially more information than the single recorded survival in Step126. Every check still follows separately from a forced survival, so no assumption of simultaneous survival in different failures enters the graph argument. For a demanded position also record whether some such start loses all its common neighbours with x. This stronger demand requires a strong reverse link even after the loss of x and of all common positions.

## Sum and verification

Use the 105 coefficients of [Step126Price.txt](../../H38/overlap/Step126Price.txt) with exactly the keys and signs in [the imported certificate](../../H38/overlap/Step126.md#certificate). Matching charges on eight–nine edges cancel since both ends see precisely the same multiset of common degrees. The two signed counts on eight–large edges use the common neighbours and common lights and cancel for the same reason. Nonnegative demands are subtracted at their source and paid by available supplies at the reverse end. On nine–nine edges both directions are counted. Every noncancelling price is nonnegative. The true total score is therefore at least

    28·993871 − 28·1000000 + 6·34091·(T−126) ≥ 32934.

Both price readers check the coefficient types and signs using integers. Absolute values are at most one million. With at most twelve incidences and twelve common positions per term all local scores fit signed 64-bit arithmetic.

| Degree | Assignments or masks | Imported upper bound | Nonnegative preliminary small scores | Passing those checks | Independent small upper bound |
|---:|---:|---:|---:|---:|---:|
| 8 | 1,040,400 | −101 | 464,499 | 51,293 | −2 |
| 9 | 25,385,540 | −98 | 1,076,819 | 1,290 | −2 |
| 10 | 732,327 | −83 | | | |
| 11 | 18,847,722 | −96 | | | |
| 12 | 503,440,487 | −97 | | | |

The independent small upper bounds include early negative estimates, including estimates on unrealizable assignments. Thus their values can differ from the imported maxima. All five degrees give a strictly negative upper bound, contradicting the sum. This rules out M=126 even when U or I exceeds 126.
