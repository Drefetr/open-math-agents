# Simultaneous pure contacts at four bare edges

Assume the [common hypotheses](README.md) with a pure exterior. All edges
meeting Y are bare. Parts 1–3 also allow a deficient centre. Parts 4–5
assume saturation. We adapt the exchange argument of
[Order67Hall111](../../../edge111/Order67Hall111.md), using a new
restriction on bare spokes and a new incidence certificate.

## 1. The local score

Write J = G[A], Lᵥ = N(v) ∩ A, dᵥ = |Lᵥ|, bᵥ for internal bare degree,
Tᵥ = 13−dᵥ and σᵥ = 13−deg_G(v). Thus v has Tᵥ−σᵥ exterior contacts.
Internal degrees range from 8 to 12 by
[RestoreOne](../../../../inactive_recurrence/closure43/RestoreOne.md),
and bᵥ ≤ dᵥ−8. The 114 edges of J give Σ(dᵥ−8) = 28.

Each Lᵥ is safe. On a safe d-set S in A let W count the number q of
highs reached plus the sum of hit multiplicities clipped at two.
This is 3q minus the number of singletons. In the triangle-free comparison
graph the unhit positions and any i groups of singletons grouped by anchor
have independence number at most 13−d+i. Keep the other d−i anchors to
see this. Each group is independent by bareness and has size at most
min(5,14−d). We use exactly the [private group audit](../../../../integration/round3/Private.md)
and [Coverage](../../../../inactive_recurrence/Coverage.md).

| d | Maximum unhit order | Caps C starting at this order and descending |
|---|---:|---|
| 8 | 17 | 21, 40 |
| 9 | 13 | 18, 26, 30 |
| 10 | 8 | 24, 30, 33, 35 |
| 11 | 5 | 22, 26 |
| 12 | 2 | 24 |
| 13 | 0 | 13 |

Elsewhere C = d min(5,14−d). For l extra unhit positions and a extra
private group members, minimise q + max(q,2q−C+a) over z = 42−q ≥ 0,
taking C at z+l within range. Call the result f(d,l,a). It bounds W from
below since the original singletons number at most q and at most C−a.
An empty range rules out the configuration. Write f(d) = f(d,0,0),
giving 52,63,75,84,96,113. Put rᵥ = W(Lᵥ)−f(dᵥ) ≥ 0.

## 2. Bare spokes and the gain g

Consider a high y with k = 2 or 3 contacts in A. They are independent
by purity. For contacts v and x write h = |Lᵥ ∩ Lₓ|.

**No double block at h ≤ 2.** If a is joined by bare edges to both v and
x then Lᵥ and Lₓ are both disjoint from Lₐ. Their union fits in 25−dₐ
positions. The marked degree minimum gives

    h ≥ dᵥ+dₓ+dₐ−25 ≥ 9+9+10−25 = 3.

At h = 1 at most one direction is blocked. At h = 2 each common
position carries at most one bare spoke. At least one of v,x has at most
one bare spoke to these two positions. This holds simultaneously at all
centres for every [bare graph](Shapes.csv), including the four-cycle.

At root v classify each other contact x as follows.

* Free if h = 0, or h = 1 with the edge from x to the common anchor marked.
* Private if h = 1 and blocked. At h = 2 also take x as private if bₓ ≤ 1.
  When k = 2 and h = 2, choose one guaranteed private direction as above
  even if both b values exceed one. Try both choices in the relaxation.
* Leave the other partners unused.

All free partners can join the unhit set, as each sees at most one
retained anchor and only by a marked edge. At d ≥ 9 put all private
partners into groups of common anchors, choosing the bare spoke when
present. Dropping that group's anchor leaves at most one marked contact
per added member. Old group members miss the added member by bareness.
The partners are independent, and Y together with the partners is
triangle-free. In an independent selection old positions miss all retained
anchors. The added positions cannot form a triangle with those anchors.
This proves the augmented comparison, including the group bound
14−d ≤ 5. For l free and a private partners this gives f(d,l,a), setting
a to zero for this option at d = 8.

Alternatively add i free partners as anchors, 1 ≤ i ≤ min(l,13−d), using
the i smallest T values. Safety is preserved. The private partners still
qualify, since they miss the new anchors. The new score is at least
f(d+i,0,a). Its increase is bounded by

    2 ΣT − max(i−1, max(T)−(14−d−i)).

The common y saves at least i−1. A new anchor can have at most
14−d−i private hits, and each other hit saves at least one if considered
last among the additions. Use the larger saving. This formula with
actual exterior degrees is nondecreasing in each degree, so T remains
valid with a deficient partner.

For d = 8 and two free partners of T = 5 we also use W ≥ 57.
Indeed W ≤ 56 with two extra unhit positions forces q = 28, since q = 27
would cap singletons at 21. All hits are single. Adding both anchors
raises W by at most 19 and must reach 75. Equality requires ten new
incidences, with only y repeated and all nine newly hit positions previously
unhit. Then q′ = 37 and C(10,5) = 35 forces W′ ≥ 76, impossible.

Subtract f(d) from the best bound to obtain gᵥᵧ ≤ rᵥ. For other k use
g = 0. Each centre pays gᵥᵧ/Tᵥ on each incidence, leaving a nonnegative
margin Rᵥ = rᵥ − Σᵧ gᵥᵧ/Tᵥ.

## 3. Exact charge identity

Let p(d) be 1, 2, 2, 3/2, −7 for d = 8 through 12. At high y sum
(m−1)₊ + (m−2)₊ over all centres v, where m counts y's contacts in Lᵥ.
Call this loss ℓᵧ. Define

    Cᵧ = 2 − Σ p(dᵥ) + ℓᵧ + Σ gᵥᵧ/Tᵥ

with sums over contacts. Since T(2d−p)+22(d−8)−f(d) = 23 and
Σ W(Lᵥ) = 2 Σ dᵥ(Tᵥ−σᵥ) − Σ ℓᵧ, we have

    Σ Cᵧ + Σ Rᵥ = 43 − Σ σᵥ(2dᵥ−p(dᵥ)).

Here 43 = 25·23 + 42·2 − 22·28. Both Cᵧ ≥ (11/4)[k≥3] and
Cᵧ ≥ (11/4)(k−2) hold. At k = 0,1 they are immediate. For k ≥ 4 the
union fits in 25−k positions, so d−p ≥ 7 gives Cᵧ ≥ 8k−23.

For k = 2,3 the loss equals the sum of pair intersections. [Pure.py](Pure.py)
checks all cases through loss eight. A larger loss gives Cᵧ ≥ 2−6+9.
Enumerate all contact types (d,b) with Σb ≤ 4, since no bare edge has
both ends among the contacts. Try every triple cell t up to the smallest
intersection for three contacts. The union has size Σd−ℓ+t ≤ 25−k.
Each contact's pair intersections less t must fit its neighbourhood.
At h = 1, blocked spokes at a given endpoint are distinct unless t is
positive. Their required number cannot exceed b. Further compatibility
conditions are relaxed. The code checks 1,123 pair patterns and 25,283
triple patterns with exact fractions.

## 4. The cheap vertices under saturation

Now σ = 0 and K = 97. By [restoration](Restore.md) and the comparison
argument in [README](README.md), N ≥ 15 highs have k ≥ 3.
Hence N = 15 and the total of cᵧ = Cᵧ−(11/4)[k≥3] and all Rᵥ is 7/4.
No k = 0 or k ≥ 4 fits, since its c is at least 2 or 25/4 respectively.
There are exactly two ones, 25 twos and 15 threes.

The 27 cheap vertices with k ≤ 2 induce a triangle-free graph of independence
number at most seven. Three copies of a given pair of contacts would be
independent, by bareness. Their cheap neighbourhoods have total size at
most 21 counting multiplicity. Each has at most five private neighbours
since these form an independent set together with the other two roots.
The union therefore has size at most (21+15)/2 = 18. At least six cheap
vertices avoid the triple and supply an independent three by R(3,3) = 6.
The six together reach at most 2+6 = 8 positions, impossible. Indeed the
missed set has safe cap seven. Delete at most two vertices covering two
of its bare edges if needed. By [TwoBare](../../../../active_contacts/round3/TwoBare.md)
at most fourteen remain. Thus the six must reach at least nine.

For a fixed v let z count its two-contact incidences having h = 0.
At least ⌈z/2⌉ distinct partners occur. All distinct such partners can
join the unhit comparison simultaneously. They miss the anchors. On at
most five partners colour the marked edges by a five-cycle and its
complement. Keep all bare edges and one colour. Together with Y this
is triangle-free and independent sets are safe. Consequently
rᵥ ≥ f(d,⌈z/2⌉,0)−f(d).

## 5. Joint test at all 25 centres

[Prices.json](Prices.json) supplies rational values x for incidence keys
(d,k,g,flag) with flag one exactly at two-contact zero intersections.
They were found by linear programming. Only exact inequalities are used.
Ignore exterior rows costing c > 7/4, and keep the smallest c for each
list of keys. Every remaining row satisfies Σ x ≤ c. The verifier then
enumerates all multisets of T incidences per degree, including repeated
keys. At most two ones occur. Take the least r allowed by the maximum
individual gain and the distinct-partner bound. Ignore lists with
R > 7/4. Increasing r can only increase R. At each centre, with n₁ and
n₂ the counts of ones and twos there, the verifier checks

    Σ x + R ≥ (−5 − 11(d−8) + 29 n₁ + 19 n₂)/180.

There are 146 exterior tests, 46 keys and 3,273 centre tests. Sum over
all centres. Every incidence is counted once on each side of the two
tests. The required budget is at least

    (−5·25 − 11·28 + 29·2 + 19·50)/180 = 115/36 > 7/4.

The gap is 13/9, excluding the saturated pure tuple.
