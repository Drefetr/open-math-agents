# Paying for several contacts at the same exterior vertex

Use the notation in [README](README.md). Write J for the full induced graph on A. Write Y for the exterior, including any inactive lows. The first bound below works also on the support of a single critical graph of order 24 or 25, in place of A. The only exterior assumption for that bound is the inherited good colouring. Write d for an **internal** degree. Minimum degree is eight. At d=13 the private bound would require 71 or more incidences from its neighbourhood to Y, where only 65 are possible. Hence d≤12.

## A linear inequality for each price row

Let K(y) be the number of contacts from y in Y into A, j(y) the marked among them. Put N = number with K≥3 and L = number with K≥4. Put m = Σ j(y), Z = e+2B, u = Σ over A of total degree slack, B the number of internal bare edges. Let n count the vertices of positive marked degree in Y. For each row of [prices.csv](prices.csv), using λ for the last column, π for penalty, and writing the columns N,L as coefficients ν,ℓ, define

    s_d = (U+V)d − p_d
    t_d = C − t(d−8) + x_d − (13−d)s_d.

Here x_d is the floor for U,V from [Coverage](../Coverage.md) on exactly 67−a exterior positions. All s_d and t_d are nonnegative. Then

    tZ + Σ_A [s_d(13−deg_G) + t_d] + g m + λ(m−3n) + νN + ℓL
        ≤ aC + (67−a)R + 8πB.                                      (1)

The coefficient R is an intercept. The R in the graph definitions is the critical edge union.

For a safe anchor set S take the coverage score U w₂ + V(c−2l/5), where w₂ is the sum of multiplicities capped at two, c counts reached exterior vertices, l marked singles. For each selection of maximum independent subsets of marked singles at their respective anchors put q equal to c less the number selected. The private bounds on P plus the number of five-marked-single groups, indexed by z=67−a−q in descending order, are as follows. Continue each row with d min(5,14−d).

| d | First z | Bounds |
|---:|---:|---|
| 8 | 17 | 21, 27 |
| 9 | 13 | 18, 26, 30 |
| 10 | 8 | 24, 30, 33, 35 |
| 11 | 5 | 22, 26 |
| 12 | 2 | |
| 13 | 0 | |

Minimise U max(q,2q−bound)+Vq. This is exactly `coverage.floor`. The private caps are imported from the historical checks cited in Coverage. An anchor of internal degree p raises the score by at most (U+V)(13−p).

Sum the score for S equal to each internal neighbourhood. At y let the degrees of its K contacts in increasing order be d_i. Let D' be their sum, W the union size of their internal neighbourhoods, η=D'−W, T the total multiplicity above two and M the number of singleton positions hit via a marked contact. The contribution is

    (U+V)D' − Vη − UT − 2VM/5.

A bare contact is isolated among the contacts. If j≤1 all are isolated. Thus W≤a−K+j, improved to a−K for j≤1. The sum of the first j degrees is a lower bound on the total marked hits. Nonsingleton positions account for 2η−T hits, so M is at least the positive part of this lower bound minus 2η. The resulting lower bound on Vη+2VM/5 is nondecreasing in η. Also T≥D'−2W.

For K=2,3 and j≤1 we can pay extra from excess over x_d at a root of degree d. For a partner of degree p with at most one common internal neighbour, enlarging the root neighbourhood by that partner is safe unless a bare edge joins the partner to their common neighbour. The two contacts are nonadjacent. If enlargement works, pay

    max(0,x_(d+1)−x_d−(U+V)(13−p)) / (13−d).

Use the maximum over partners at a fixed incidence. No root makes more than 13−d payments. A blockage needs a common neighbour and p≥9 since the partner already has eight marked neighbours inside. Say y is dirty if some contact is an endpoint of an internal bare edge. There are at most 8B dirty vertices, since each endpoint has at most four exterior neighbours.

The local inequality proved by [repay.py](repay.py) is

    Vη + UT + 2VM/5 + payments + π[dirty]
      ≥ Σ p_di − R + ν[K≥3] + ℓ[K≥4] + gj + λ(j−3[j>0]).

The checker takes all sorted degrees for K≤13 and all j. If the union estimate is insufficient it enumerates pair intersections, the triple region and the resulting singleton counts. At a triple the sum of pair intersections is η+T. Each pair intersection is at most η, so ones larger than the remaining budget are harmless. The checker separately permits every possible blocked direction at a dirty position. Summing the local inequalities, cancelling payments and using |{j>0}|≤n proves (1).

[extras.py](extras.py) computes extra guaranteed savings at K≥4 by minimising the generic gap at fixed j. For an all-high exterior, minimise the total extra over n positions with j in 0,…,7 summing to m. Ignore the extra for j≤3. Additionally at least (L−n)₊ pure positions have K≥4. For n mixed highs the marked cut satisfies m≥3n+2 when n>0, by [Peeling](Peeling.md) and [Tight](Tight.md). Each such high has j≥6−n, so L≥n for n≤2. Always 4L≥m−3n.

## A clean support with Z=28

At a=25 the row t=607 gives, even with arbitrary inactive lows,

    607 Z + 397 u ≤ 17807 + 200 B.                                (2)

In fact the minimum s_d is 397. The prior ambient cap is Z≤30. Thus e≥28 forces B=0 if e=28 and is impossible if e≥30. At Z=30 and B=2 the sides differ by three. This bound uses neither signing nor the new safe-eight tests.

Now assume an all-high exterior, B=0 and Z=28. Put r equal to the row t=665, so U=V=30, prices (25,55,55,55,55), R=55. After paying tZ the right side of (1) is 1565. The root floors are (1560,1890,2250,2520,2880,3390). The minimum s_d is 455. We strengthen this row as follows.

* Every pure y with K=3 pays at least **12 more**. For a contact i with both pair intersections ≤1, add both other contacts to its internal neighbourhood simultaneously. All three are independent, and there are no internal bare edges. For d_i≤11 this allows the payment with x_(d_i+2) and both partners' costs. Take the maximum with the existing payments. [top.py](top.py) checks all triples. With U=V the cost before payments is 30 times the sum of the three pair intersections, so sums ≥6 already suffice.
* For a pure high of K≥4 the extra is at least 227. Indeed 30d−p_d≥215, so it is at least 245K−753, which gives 472 at K=5. A high with no contacts has an extra 55.
* With exactly one mixed high every marked single is selected. Then the score U w₂ + V(c−l) is at least x_d, since c−l=q. A new anchor increases c−l by at most one per incidence, even if a singleton becomes multiple. Thus all the same payments work when we subtract VM in the local formula. The charge for the sole mixed high, beyond ν=58 but **replacing** its g, λ and extra charges, is at least 412 at m=5 and 597 at m=6. To check, use M≥Σ_{i≤m} d_i−2η+T. At m=6 the nonbipartite marked link contains an induced five-cycle. The sixth vertex meets one or two positions on the cycle, since it lies on a triangle with the root and the link is triangle-free. Every link degree counts hits on the corresponding contact position. Thus T≥1, and T=1 implies a marked singleton there. The checker minimises over all degrees, W and T including these conditions.

## Counting simultaneous triples

By [RestoreOne](RestoreOne.md) any safe eight costs at least 18 when B≤1. When B=0 at equality every contact is private and bare. For a fixed position x in A take all K≤2 highs together with the K=3 highs meeting x. This set contains no safe eight. In fact if s≥1 of an eight are such triples, at most 17 positions are reached. With 17 reached there are sixteen private positions when s≥2, exceeding the bound 15 at z=8 of RestoreOne. With s=1 the cost is at most 17. At z=9 exactly 15 positions other than x are reached by at most 16 incidences away from x. Hence at least 14 are private. There is no room for a move, and the bound without a move is ten. Values z≥10 are impossible. This proves the assertion for all s.

The comparison graph on this set is triangle-free and its independent sets are safe. Apply [McKay and Min, 1992](https://doi.org/10.1002/jgt.3190160111), R(3,8)=28. Thus at most N−15 triples meet each x. Summing gives

    N ≥ 15,    3(N−L) ≤ 25(N−15).

The lower corners for (N,L) are (15,15),(16,8),(17,1),(18,0). For B=1 the same Ramsey argument without x gives N≥15 and if N=15 there can be no triples, using one triple and all 27 cheaper highs. With B≤3 the weaker N≥15 follows from [EightThree](EightThree.md).

At B=0, Z=28, three or more mixed highs need m≥12 and already cost 56·12+46·2+58·15>1565. Two need m≥9, so the charge 56·9+46·3 plus 58N and 227(L−2)₊ exceeds 1565 at every corner. One with m=7 needs a further 356 by the generic extras, also impossible. With one remaining mixed high or none use

    455u + 58N + 12(N−n) + 215(L−n)₊ + (0,412,597)_m ≤ 1565

with the last term indexed by m=0,5,6. This leaves only m=u=0, 17≤N≤22 and L≤1. K≥5 is impossible by the 472 extra. Writing k_i for the number with K=i, the total 97 forces

    2k₀+k₁=N+L−13 ≥ 5,    55k₀+70N+215L ≤ 1565.

[top_counts.py](top_counts.py) gives all 20 histograms in this relaxation by two enumerations.

## Charging the exterior neighbourhoods back to the same histograms

All 42 highs are pure here. For high y let d now be its total degree, k=K(y) and q=d−k. Its q exterior neighbours form a safe set. Let w be their total contact count. At q≥8 the eight cheapest cost at least 18, so w≥3q−6. At q=7,6,5 we have w≥12,7,1 respectively. To see this, in the unreached part of A a triangle-free set of size 14−q would suffice. A K₄-free graph with no triangle-free six has at most nine vertices by [Restore](Restore.md). To increase the forbidden size by one, take a vertex v. Its neighbourhood is triangle-free, so has size at most the previous forbidden size. Delete v and a vertex cover of that neighbourhood. Any triangle-free set in the remainder extends by v. A triangle-free graph on at most 6,7,8 vertices has cover size at most 3,4,5 respectively by R(3,3)=6 and the trivial bound at smaller sizes. This gives order bounds 13,18,24 as claimed.

By diameter two also w≥25−13k, counting the A vertices accessible directly and through the k active contacts. In particular k=0 forces d≥8 since w≤3d+1. Write f(d,k) for the maximum of zero and the applicable lower bounds above. Double counting gives Σ w=Σ kq, whence

    Σ (3−k)(11−k)−252 ≤ Σ [(3−k)(11−d)+3q−6−f(d,k)].

After subtracting 3[k=4] at each high the right summand is at most 11,12,9,5,3,0,0,0 for d=6,…,13. The left side after the same subtraction is at least 18 on the 20 rows. In particular

    11n₆+12n₇+9n₈+5n₉+3n₁₀ ≥ 18,    Σ (11−d)₊ ≥ 6.

The second inequality uses the same pointwise test. Thus at least two highs have degree below eleven. In the histogram scan, for l pure highs below ten with total shortfall τ from nine, the maximum of the first four terms is min(5l+4τ,6l+3τ,14l−τ) by the successive increments 4,3,−1. This rules out the all-eleven-and-twelve family on the clean top layer.
