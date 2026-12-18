# The completed host at 33 highs

Assume a reduced, noncolourable host with H=33. This is a theorem on
the **final** host. In particular one cannot apply the conclusion to
an arbitrary host that started with 33 highs.

The host satisfies the original-host tests in its own right, with no
further high completion needed. By [Layer](Layer.md), a≥26, e≤22 and
m≤D−e≤9 where m counts marked edges crossing A. By [SmallCut](SmallCut.md)
there are at most two marked exterior vertices. The pure degree floor
after completion gives r=34−a≤2, hence a≥32. The strict mixed-price
inequality 2E>a gives E≥18. Layer now gives D−e≤7, so r≤1.
At a=33 one needs 5≤m≤7. At a=34 the original roster gives e≤20.

## Restricted prices

Use the notation of Layer.py. Every vertex has d≥6 and any positive
marked degree h is at least five. Its marked link is nonbipartite, or
the spokes could be signed. Thus an independent set of size k in the
link has k≤h−3. Indeed the remaining at most two vertices either form
an independent set or an edge whose endpoints have disjoint neighbours.
In either case the link is bipartite. Here k is the **link independence
parameter** of the vertex column, distinct from critical degree. An
exterior marked degree within the exterior is at most one. No inactive
low is pure. Use the [stability table](../../active_contacts/stability.csv)
at a=33 for X≥88 and at a=34 for X≥85.

Run `python3 -B Complete.py` after Layer. The price h33_0 uses the
ordinary small-debt triple without any starter deduction, both
summed comparison rows, and m≥5. All 24 cut columns are impossible.
This leaves a=34.

For a=34 use the grouped root rows too. For any witness Q all active
vertices belong to Q by [Restart](Restart.md). Let j be marked degree
inside A, and let g have values 0,0,513,513,1400,2596 on 8 through 13.
At degree in Q, g bounds the local slack below by [MaxNine31](MaxNine31.md)
and the large-degree part of [No13](No13.md), which is independent of
the excess. The successive increments of g are at most 1524. Replacing
degrees in Q by j adds e−E(Q) degree units. Thus [Strict25](Strict25.md)
gives

    Σ_A g(j) ≤ 1524e−760a−312.

At e=18 this is 1280, so j≤11 and at most two positions reach ten.

## Width descent

The following are the largest corrected numerators. Negative feasibility
prices exclude their whole domains. A width price with numerator N gives
W≤1360+⌊N/10¹⁰⌋. Apply a price with upper parameter U only after bounding
W≤U. The initial cut caps come from Layer.csv.

| Price | Numerator |
|---|---:|
| h33_0 | −7038716413207 |
| pc20 | −1276615849888 |
| wc20_1370 | 80836734373 |
| wc20_1368 | 71111420619 |
| wc20_1366 | 55741865103 |
| wc20_1364 | −323281533261 |
| v5_1368 | −829333709218 |
| v6_1366 | −3738503030395 |
| v7_1364 | −8328141719691 |
| wc18_1374 | 135033792980 |
| p1360 | −206577720074 |

For e=20 the price pc20 excludes W≤1362. This covers m>0 since then
D≥25. For m=0 every high is pure, and W equals four times the number
of bare edges plus 8a+e. Start with W≤1370 and iterate the four wc20
prices, rounding down to W≡e modulo four. This contradicts pc20.

At e=18, if m is positive then m=5,6,7 and exactly one high has any
marked edges. All its marked edges are crossings. Every active vertex
sends at most one crossing. For pure highs of degree 10,11,12,13 the
number of bare neighbours outside the highs is at most 7,6,5,4 by
[Families](../../pure_neighbourhoods/Families.md). Use the restrictions
on j above. Since D≥18+m, Layer supplies the indicated caps for the
three v prices, excluding this case.

For m=0 use wc18_1374 and p1360. This gives **W in {1362,1366,1370}**.
All highs are pure, E=e=18 and

    W = 630−2D+2Σ_high b,
    X = W/2−612+D+Σ_high (9−b)₊ ≥ 69+D.

The [integration projection](../../integration/JointProof.md) has X
upper endpoints 96,95,94,94,93,93,92,91 at D=18 through 25 for these
keys. So **18≤D≤23 and X≥87**. See Bridge.py for the intersection.
The six D values remain necessary candidates only.
