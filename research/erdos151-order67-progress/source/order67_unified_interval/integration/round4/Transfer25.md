# Two inactive lows are necessary at induced excess 22

Assume the historical **reduced, completed, noncolourable** order-67 branch with 34 ≤ H ≤ 41 and critical support A of size 25. Keep all ambient labels. Suppose the induced marked graph on A has 111 edges and marked minimum degree at least eight. Write Y for the complement of A. Then

* A has exactly three internal bare edges, all its vertices have degree 13, and its marked cut has size c = D−22 ≥ 12.
* Y has **at least two vertices of marked degree at least eight**. In particular H ≤ 40. Together with the separate saturated Hall exclusion at H = 42, this bounds induced e by 20 when a = 25 and H ≥ 41.
* If n exterior vertices have positive marked degree, then max(36(c−n),102c−168n) ≤ 426.

The excess here is induced. This does not require a minimal 111-edge witness. The argument does not give a 110-edge ceiling at H ≤ 40 or a bound on an entire larger union.

## Transfer of costs

Use the [reduced branch inputs](../JointProof.md) and [v3 transfer](../round3/v3/README.md). The graph is K₄-free with no safe fourteen and maximum degree 13. There is no nonempty signing meeting every touched triangle in both signs. Minimum ambient degree six follows from diameter two. A high has at least six bare neighbours, so its marked degree is at most seven. An inactive low therefore has positive marked degree. Every positive marked degree is at least five. In fact a bipartite link on the marked neighbours would allow a signing just of those spokes by the two parts, and a triangle-free nonbipartite link has order at least five.

Put r = 42−H, the number of inactive lows. Then 1 ≤ r ≤ 8. The exterior, even enlarged by up to two active positions, has a good marked-edge colouring by the [order floor](../../critical_transfer/round3/README.md). Independent sets of the comparison graph of bare edges and one marked colour are safe. The exterior may have marked edges.

Let B count internal bare edges, u sum the active degree deficits and K = 103−2B−u count all cut edges. The [preliminary price](../../inactive_recurrence/closure43/Prices.md) gives
`607(22+2B)+397u ≤ 17807+200B`, so B ≤ 4. For B = 0, 1, 2 the lower bounds on K are 104, 102, 100, respectively, all impossible. These use [Weighted](../../active_contacts/round3/Weighted.md) and the [restored eight](Saturation.md). They count all contacts of safe exterior sets and require only the comparison colouring.

With k total and j marked contacts at an exterior vertex use the endpoint prices in [Saturation](Saturation.md) and the [110-edge cost check](../../hall/edge110/README.md). The total charge budget is

    19770 + 102B − 660(22+2B) − 450u.

For B ≤ 4 the charge is at least 78(k−2). This uses the verified k = 4 refinement. The incidence proof works at induced e = 22 since the type range, coverage, unhit enlargement and private-group exchanges depend on the support size, degree bounds, ambient labels and colourability just stated. Summing inserts the actual induced excess. Neither the all-high mixed degree list nor the e = 20 masks enter this step. For B = 4 this would require 78(11−u) ≤ 378−450u, impossible.

Thus B = 3. By [EightThree](../../inactive_recurrence/closure43/EightThree.md) and R(3,8) = 28 at least fifteen vertices have k ≥ 3. After reserving 78 per such vertex the remaining budget is at most 426−450u. The charge beyond this reservation at each vertex is at least `max(0,102j−168)`. Consequently u = 0, K = 97 and c = D−22. As j is integral, the extra charge also bounds 36(j−1). Summing on the n positions of positive marked degree gives the stated inequality. **The same 426 upper bound applies to the extra charge on any subset**, since every omitted extra charge is nonnegative.

## The small cut

Use [SmallCut](../../simultaneous_selection/transition/SmallCut.md) and [Eleven](../../simultaneous_selection/transition/Eleven.md) with r ≤ 8, in the completed host. Since n ≥ r > 0, one has c ≥ 5. At c = 9,…,11 one has n ≤ 2, already exceeding the budget by the marked price. At c = 5,…,8 one has n = 1, forcing c = 5 by the same price.

The sole positive exterior vertex y then has five marked contacts. Its total charge is at most 426+78. At k ≥ 6 the union floor 210k−690 already exceeds this, so k = 5. All other exterior vertices have only bare incidences. Apply the [spoke calculation](Saturation.md) from this point. Its only use of the all-high hypothesis earlier was to obtain one positive exterior vertex with five marked contacts. Here the small cut has supplied that conclusion. The fee calculation uses the same active types and the other 41 vertices are pure. It forces a matching of the three bare edges, five type-(9,0) contacts at y, and fifteen further incidences at these contacts. With four singletons, at least eleven incidences must earn 5/2 each against three remaining units. This excludes c = 5 even when y itself is a low. Thus c ≥ 12.

## Forcing two exterior vertices of marked degree at least eight

By [Peeling](../../inactive_recurrence/closure43/Peeling.md) and [Tight](../../inactive_recurrence/closure43/Tight.md), the marked cut of **any** nonempty q-set of vertices of marked degrees five through seven has size at least 3q+2. If all n exterior positions of positive marked degree belonged to this range, then c ≥ 3n+2. Together with 102c−168n ≤ 426 this would force n ≤ 1, impossible at c ≥ 12.

Suppose just one exterior vertex x has marked degree at least eight. Let t count its marked edges into A. The remaining q = n−1 positions of positive marked degree form a set S. We have q ≥ 1 by the same marked price. The marked cut of S consists of c−t edges to A and at most q edges to x. Hence

    c−t ≥ 2q+2.

Charging just the contacts into S gives 426 ≥ 102(c−t)−168q ≥ 36q+204, so q ≤ 6. But x has at most q marked neighbours in Y, giving t ≥ 8−q. Consequently c ≥ q+10 and the charge on all n positions is at least

    102(q+10)−168(q+1) = 852−66q ≥ 456.

This contradiction proves the claim. Both required vertices are inactive lows.

## Independent comparison

Run `python3 -B Projection.py OUT` then `python3 -B Transfer25.py OUT` here. [Transfer25.py](Transfer25.py) checks the arithmetic and lists decisions in `Transfer25.csv` for all 452 smaller-H records with a = 25 and e = 22. The labels are applied once in this order.

* `two_lows` excludes the 112 H = 41 records.
* `small_cut` excludes 12 further records with D−22 < 12.
* `contact_price` excludes nine more. Every pure position contributes at most four to X, so n ≤ 42−⌈Xmin/4⌉. Even this upper bound fails the price.
* `open` leaves 319 records untested beyond these inequalities.

This comparison on its own takes the H = 42 update from 5,995 states, 366 groups, 35,665 records to 5,966 states, 365 groups, 35,532 records. It uses the proven minimum of X on each old record and no other field from a displayed assignment. The larger assignment search includes these exclusions, so do not add the two deletion counts. Neither test affects the signed predecessor routes, which have a ≥ 26 in both orientations. In [Arithmetic.lean](Arithmetic.lean), first22, peel22, soleFive and uniqueLarge check the corresponding conditional arithmetic implications. The graph inputs and finite enumerations remain outside Lean.
