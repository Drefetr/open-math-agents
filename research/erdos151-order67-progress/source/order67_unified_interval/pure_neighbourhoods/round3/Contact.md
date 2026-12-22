# At most 112 edges in a critical witness of order 25

Work in the order-67 K₄-free host with inherited bare labels and no safe fourteen. A safe set contains no bare edge or triangle. Let A have 25 vertices, internal minimum degree at least eight, and let the exterior Y admit a good red-blue colouring of its inherited marked graph. Define

    e = 2·(induced marked edges in A) − 200
    B = number of bare edges in A
    q(y) = |N(y) ∩ A|,      K = Σ_Y q(y)
    u = Σ_A (13 − ambient degree).

**New result.** At B=0 the cut has K≥100. At B=1 it has K≥98. In particular **e≤24** for every such A. No assumption of purity on Y or diameter two enters this assertion.

For the support of the critical union the exterior colouring follows by definition. For a single 25-vertex witness in the interval, every witness lies on lows and the exterior contains fewer than 25 lows, so the [order floor](../../critical_transfer/RoundTwo.md) suffices. Thus even inside a larger union each 25-vertex witness has at most 112 edges. Its edge count can be smaller than the induced marked count. This does not apply the 25-vertex excess ceiling to the larger union.

## Imported facts and reductions

Keep one colour in Y and every inherited bare edge. This comparison is triangle-free and all its independent sets are ambient-safe, by the good colouring. A vertex of contact count i has comparison degree at most 13−i since ambient neighbourhoods are safe. All subsequent nonneighbours and independent sets in Y refer to the comparison graph. Contacts into A always use the original graph.

For a safe exterior set T let Z consist of the active positions missed by T. Every safe subset of Z has size at most 13−|T|. In particular if Z has no bare pair its triangle-free subsets have that cap. Use [Caps](../five/Caps.md), [Nineteen](../five/Nineteen.md) and [RestoreOne](../../inactive_recurrence/closure43/RestoreOne.md). For B=0 or 1 the following are necessary sums of q on independent sets.

| Size | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|
| B=0 | 7 | 11 | **14** | 18 |
| B=1 | 6 | 11 | 13 | 18 |

At five, deleting a cover of the bare edges leaves at most 18 vertices. At six and seven the bounds with at most one bare edge are 14 and 12 by the extension results in Caps. At eight the 18-incidence theorem is RestoreOne.

**The seven improvement.** At B=0 suppose the sum on seven is at most 13. Drop a highest-cost member y. The remaining six have sum at least 11, so q(y)≤2. Since y maximises cost it has cost two and the remaining sum is exactly 11. They leave 14 uncovered positions D in A. The set D together with y has safe cap seven. Indeed any safe subset extends by the six, since no edge joins them to D and all seven together are safe. This remains true if y has marked edges to some of the six. By the cap-seven extension theorem y needs **four** contacts into D, a contradiction.

Use also [Prices, Counting simultaneous triples](../../inactive_recurrence/closure43/Prices.md). Write n for the number with q≤2 and d for the number with q=3. By the Ramsey upper bound R(3,8)≤28 we have n≤27. If n=27 no triple is possible since adjoining a triple gives an independent eight costing at most 17. At B=0,

    3d ≤ 25(27−n).

For clarity, take all n together with the triples meeting one fixed position. An independent eight using triples has at most 16 contacts away from that position. If it hits 17 positions at least 16 are private, exceeding the RestoreOne limit 15 with eight missed. If it hits 16 at least 14 are private, exceeding the limit ten with nine missed. Ten or more missed are impossible. In these counts a private marked contact can be moved into the missed base as in RestoreOne. With eight missed even a single move would leave at least 15 usable private contacts at nine missed. With nine missed a move is already impossible. Thus this pool has size at most 27. Sum over the 25 positions.

## Exact recurrence

Use the Ramsey upper bounds 1,3,6,9,14,18,23,28 for independent sets of order 1 through 8 in triangle-free graphs, as in [Weight](../five/Weight.md). For comparison vertices of costs 0 through 3 store their histogram p. A state also contains an independent prefix of length t and cost w, with all remaining vertices missing every prefix vertex. Use F for the applicable row of the table, padded with zeroes.

1. Reject w below F(t). If every subset up to size 8−t can be adjoined in the cost test, stop with an undecided state. For each i≤8−t with at least R(i) remaining vertices, take the cheapest R(i). Some independent i lies there, so even the i most expensive of those R(i), together with the prefix, must pay F(t+i).
2. For **each** occupied class v choose a vertex of minimum degree within that class. Its internal degree is at most half the class size. If there is an edge in the class, its endpoints have disjoint neighbourhoods there, and otherwise all degrees are zero.
3. Try every histogram h of its neighbours with size at most 13−v and 2h[v]≤p[v]. These neighbours are independent. For each size the cheapest members must meet the floor alone and with the prefix whenever applicable. Require a nonnegative remaining histogram p−h−unit(v), and recurse on it with prefix (t+1,w+v).
4. An occupied class without a possible h certifies failure. Each class may use a different minimum-degree vertex. No compatibility of the separately retained choices is assumed.

The induction follows by taking the actual vertex and neighbourhood in each class. Every failure rules out that state, while a pass only retains a necessary condition. The C++ cache encodes (t,w) in radix 25 since w≤24, then four counts in radix 43. Both replays apply the recurrence to q≤2 alone and q≤3.

## Result and scope

Clip each q≥4 to four **only when lower bounding K**. The search omits those vertices from the comparison. Exhaust all populations on 42 vertices with n≤27 and clipped K≤101−2B. Any e≥24 would satisfy this inequality by K+e+2B+u=125.

| B | Before triple bound | After triple bound | After recurrence | Smallest clipped K |
|---|---:|---:|---:|---:|
| 0 | 51,114 | 41,886 | 5 | 100 |
| 1 | 47,295 | 41,513 | 4 | 98 |

The nine residuals are in [Contact.csv](Contact.csv). The minima are lower bounds on the true K, also valid above the search ceiling. [Contact.cpp](Contact.cpp) searches in increasing cost classes. [CheckContact.py](CheckContact.py) independently generates multisets by score 3−q and checks the identical residuals. It bounds the number of vertices with q≤1 by 13 using the five floor. No higher-degree vertices are silently reclassified as threes.

If e≥26, [Prices, inequality (2)](../../inactive_recurrence/closure43/Prices.md) gives

    607(e+2B) + 397u ≤ 17807 + 200B.

At B≥2 the left exceeds the right by at least three. At B=0,1 the new bounds and the degree sum give e≤25, impossible by parity. This proves the result. At e=24 the nine rows only concern B≤1. The same price still permits B=2,3. At B≤1 we also have u≤1. [Contact.lean](Contact.lean) verifies the arithmetic under explicit numerical hypotheses. It does not formalise the graph arguments or replays.

The separate [direct proof](Cheap.md) of the e=28 exclusion at H=42 only uses the published 20 histograms and smaller graph arguments. It is unnecessary for the general bound.
