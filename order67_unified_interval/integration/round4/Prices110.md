# Audit of the induced 110-edge filter

Use a 25-vertex critical union A in the completed reduced noncolourable host. The [common coverage and payment argument](Saturation.md) applies with ambient labels and at most two active additions to the exterior comparison. The local part below needs no saturation hypothesis. Only the later mixed-degree ranges use the all-high exterior. For the separate transfer with inactive lows see [Reprice](Reprice.md).

## Incidence prices

For internal degree d and internal bare degree b, the input types are exactly 8 ≤ d ≤ 12 and 0 ≤ b ≤ d−8 as an outer bound. In [Prices110.py](Prices110.py) we allow their sum of bare degrees to be unrestricted. For every ambient degree shortfall σ from 0 to 13−d use the [private floors](../round3/Private.md) and the endpoint price

    p = (30,60,60,45,−200)[d−8] − 51b/(13−d).

Check (13−d−σ)(60d−p)+660(d−8)−51b+450σ ≤ 690+30f(d). The actual degree is used for the number of incidences, and the full capacity 13−d divides an incidence payment. This keeps the total payment affordable at a deficient root.

At k = 2,3 contacts and at most one marked contact, all contacts are mutually nonadjacent. We enumerate the pair intersections from 0 through 6. Their sum is the multiplicity loss in units of 30, except that the marked-single penalty can be dropped here. At seven or more the loss alone gives at least 210+60−180 = 90. Otherwise the link union has size D′ minus the sum of the intersections plus the triple cell. It must fit in 25−k. If even a triple cell of size one fits and every pair meets, permit every subset of blocked unit intersections at each partner with positive bare degree. Otherwise these unit intersections are distinct there and use separate bare spokes. This relaxes consistency and never excludes a graph. At each incidence take the best of the unhit, anchor-insertion and private-group alternatives proved in [Bare](../../critical_transfer/round3/Bare.md) and [Saturation](Saturation.md). In particular the independent implementation allows private credit at a marked unit intersection as well, where dropping the anchor leaves no contact. At eight anchors and base size sixteen it uses the cap 40. The 1,040 pair and 3,426 triple tests account for all eligible endpoint types, including sums above five.

For j marked contacts amongst k write D′ and L for the full internal degree sums on the contacts and on the marked contacts. The union size is at most U = 25−k+j for j ≥ 2 and at most 25−k otherwise. A bare contact cannot see another contact. The hit deficit η is at least h = max(0,D′−U). There are at least max(0,D′−2U) hits beyond multiplicity two. At most 2η hits are at nonsingletons. Thus

    loss ≥ 30h + 30 max(0,D′−2U) + 12 max(0,L−2h).

Replacing η by h here is safe because a unit increase of η raises the first term by 30 and lowers the last by at most 24. For j ≥ 2 this lower bound alone handles every choice of marked contacts at k ≤ 3. Including payments and the term 60−Σp gives the four general floors 60,0,0,78 at k = 0,1,2,3. The sum of all exterior charges fits

    M = 19770 + 102B − 660(e+2B) − 450u.

This follows from summing the root inequalities with Σb = 2B and Σ(d−8) = e+2B. The tests with no restriction on Σb at one exterior vertex justify these charges even above B = 5.

## Four contacts and the signed correction

For every population of 0 to 13 contacts, tabulate the largest price sum for each degree sum by adjoining a degree 8 through 12 at a time and using b = 0. Combine the marked and other tables, minimizing the displayed loss plus 60 less the two price sums. Finally take the maximum with the general floor (78 from k = 3 on). This independently gives all 105 values of C(k,j) in [Prices110.txt](Prices110.txt). In the historical checker replacing a degree above nine by nine only lowers the loss bound and weakly increases the price, so the tables have the same minimum.

At k = 4, in order of increasing j the costs are 270,270,210,216,318. The crude union bound 210k−690 would give only 150 against a required 156. With the table, summing C(k,j) ≥ 78(k−2) gives 78(K−84) ≤ M. At e = 20 one gets 78(21−2B−u) ≤ 6570−1218B−450u, hence B ≤ 4 and B = 4 implies u ≤ 1.

Use a baseline b(k) of 60,0,0,78 at k = 0 through 3 and 270+240(k−4) above. The table shows C(k,0) ≥ b(k). **The difference at a mixed high can be negative.** Already at (k,j) = (4,2) the correction is −60. At (6,6) it is −180. These are numerical examples in the relaxation. No graph realisation is assumed. Replacing the correction by its positive part would fail as a lower-bound argument.

## Two independent optimisations

In the reduced H = 42 branch every positive marked exterior degree p is 5, 6 or 7. A bipartite link permits signing just its spokes, and a high has at least six bare neighbours. The count of exterior marked neighbours is at most m−1 because only mixed highs can occur. [Audit110.py](Audit110.py) enumerates q from 0 through min(p,m−1), sets j = p−q and tries k = j,…,j+13−p. Thus bare contacts never consume the last slots reserved for marked neighbours. It processes degrees in descending order by an exact recursion on the remaining marked total.

1. For rates (s,t) = (0,78),(78,0),(36,42),(0,0),(60,18),(72,6), minimize C(k,j)−s(k−2)−t[k≥3] over mixed highs subject to Σj = c. The pure remainder is nonnegative at each k. Restore s(K−84), and also 15t for B ≤ 3 by [EightThree](../../inactive_recurrence/closure43/EightThree.md). Each bound separately must fit M.
2. For B = 2,3 use the independently checked [profile recursion](Recursion110.md). At fixed counts L of last-class vertices and R of extra incidences above four, retain the least baseline among profiles fitting K and the cheap-triple restriction. Its value includes 240R. Subtract the actual mixed usage from the two available capacities while minimizing the signed differences, still at Σj = c. Terminal capacities need only be nonnegative. The dropped constraints include agreement with the cheaper weight counts. Any real population is represented, and passing does not prove agreement.

The second calculation has no six-unit cutoff. Each step consumes [k≥4] units of L and (k−4)₊ units of R. Their sum never decreases along a partial assignment, so the published truncation at six is valid at these targets where L+R ≤ 6. Also c ≤ 3m+L+R follows automatically. The top-down search makes neither early rejection on the current charge nor any sign assumption. The original integer sentinel 10⁶ cannot compete with a finite optimum, since even 42 charges of absolute value 6,000 each have smaller total magnitude.

## Check on the full masks

The induced layer begins with 1,336 v3 histograms. The saturation filters remove 78, the rate tests next remove 141, and profile tests next remove 529. The remaining 588 rows match [Survivors.csv](../../hall/edge110/Survivors.csv) byte for byte, including E and every bit of Xmask. The 196 keys after omitting E are used only for counting. Reuse of the optimisation at a common (B,u,D,m5,m6,m7) is valid because it uses only that information at fixed e = 20. It never transfers a mask. No single-witness test, claim of a common realisation, or additional inequality for unsaturated centres from [Overlap Hall](../../hall/Order67OverlapHall.md) enters the filter.
