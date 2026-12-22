# A mixed exterior is impossible at four bare edges if N ≥ 15

Work in the [110-edge layer](../../README.md) with 25 active positions A,
42 exterior highs Y, induced marked excess 20 and four bare edges within A.
Write N for the count in Y with at least three contacts into A, m for the number
of mixed highs, c for the marked cut size and u for the degree shortfall on A.

**Claim.** If N ≥ 15, then m = c = 0. This implication uses no histogram filter.

## A charge linear in the marked cut

Use the score, payments and prices of [Check110](../../Check110.py),
including the shared intersections of [Bare](../../../../critical_transfer/round3/Bare.md).
Here the ordinary score is 30 times the sum of reached highs and
clipped multiplicities, less 12 per marked singleton. The total charge
available is at most

    25·690 + 42·60 + 51·8 − 660·28 − 450u = 1698 − 450u.

Indeed take prices 30,60,60,45,−200 at internal degrees 8 through 12
and subtract 51b/(13−d) for internal bare degree b. For a centre of
shortfall σ the bound checked in Mixed.py is

    (13−d−σ)(60d−price) + 660(d−8) − 51b + 450σ ≤ 690 + 30f(d).

Sum over centres using Σb = 8. At each centre the payments fit its
score surplus above 30f(d). At each high the charge is 60 plus loss
and payments, less all contact prices. Loss means the difference
between the naive 60 per incidence into each anchor set and the
actual score contribution.

At an exterior vertex let k count its contacts and j the marked ones.
Write D' and L for the sums of the internal degrees of all contacts and
of marked contacts, respectively. The deficit η of the active neighbourhood
union from D' is at least D'−25+k−j, since the k−j bare contacts lie outside
the union. At most 2η hits are at repeated positions. Thus the ordinary
loss is at least 30η+12(L−2η) = 6η+12L.

A contact of internal degree d and price p has 18d−p ≥ 102 and 6d−p ≥ −6.
Adding 60 and subtracting all contact prices gives charge at least

    60 − 6·25 + 6(k−j) + 102j − 6(k−j) = 102j − 90.

Payments are nonnegative. Use this bound at the mixed highs and the
inherited 78[k≥3] at all pure highs. The sum is at least
78N + 102c − 168m.

For m ≥ 3 use c ≥ 3m+2 from [Tight](../../../../inactive_recurrence/closure43/Tight.md).
Then 102c−168m ≥ 618. At m = 2 the cut is at least nine, since the marked
degrees sum to at least eleven unless both are five, and there is at most
one internal marked edge between the highs. For two fives
[Peeling](../../../../inactive_recurrence/closure43/Peeling.md) gives ten.
Thus 102c−168m ≥ 582. Either bound exceeds 1698−15·78 = 528.

## Moving a sole mixed high into the unhit set

Let y be the only mixed high. For every safe anchor set S in A of size
d from eight through thirteen, call y eligible if its hits in S form a
nonempty independent set and all edges from y to these hits are marked.
Replace its contribution to the score X(S) by 30 whenever eligible.
At zero hits it still contributes zero, at one bare hit 60, and at an
ineligible multiple hit 90. Every other high retains the ordinary score.
Adding one anchor raises this score by at most 60 per new incidence.
In particular an eligible set becoming ineligible costs at most 90−30.

Here are the details preserving all three payments of the
[private group argument](../../../../critical_transfer/round3/README.md).

* Put eligible y in W along with all unreached highs. All remaining
  single hits are bare. Let q count the highs outside W and P the bare
  singles, grouped by anchor. Ignoring the 30 at eligible y leaves
  precisely 30(3q−P), since the remaining multiples contribute 90.
  The [private bounds](../../../../inactive_recurrence/Coverage.md) apply.
  In fact G on Y is triangle-free, since only y can lie in a triangle.
  For an independent set in W and any i groups, append the other d−i
  anchors. Among the chosen highs only y can meet a retained anchor.
  Its edges to retained anchors are marked and their endpoints there are
  independent. The union is safe. This gives the required independence
  bound 13−d+i. Writing C for the private cap, we have P ≤ min(q,C),
  so 3q−P ≥ q+max(q,2q−C). This gives the same floor as before, also
  after safely adjoining partners to S. The incidence increment bound
  therefore preserves the payment for enlarging S.
* For a pure high with two or three contacts, its active contacts are
  mutually nonadjacent. Adjoin any zero-intersection partners to W.
  G on Y and these partners remains triangle-free, since a triangle
  there would need two adjacent partners. These extra positions miss
  all anchors. The same argument applies with the enlarged size of W,
  retaining q and P from Y.
* For the private payment at d = 9 or 10 adjoin a partner x to the
  private group of a common anchor as in Bare, dropping that anchor
  whenever its group is used. The original group consists of bare
  singles, so it misses x. After the drop x has at most one retained
  contact, necessarily marked under the payment rule. The group size
  is at most 14−d ≤ 5 by adjoining the other anchors. Use G on Y and x
  as the triangle-free comparison graph. Independent sets containing
  both x and y have no edge between them, so even a shared retained
  anchor creates no triangle. Thus the private cap now bounds P+1,
  which earns the same one unit of credit at these degrees.

Consequently every pure charge floor and the original total budget still
hold with the modified loss. No payments are needed at y itself.

The marked link of y is triangle-free by K₄-freeness and nonbipartite by
reduction. A bipartition would sign the spokes oppositely across every
touched triangle. Its vertices all belong to A, since no other high
has a marked edge. Take an odd cycle, of length at least five. At each
cycle vertex v the anchor set S = N(v) ∩ A hits y at least twice. Every
common neighbour of v and y is joined to y by a marked edge, and two
such neighbours cannot be adjacent by K₄-freeness. Thus y is eligible
at each of these distinct roots. Its previous contribution 90 drops to
30 at each, increasing its loss by at least 300 in total. Other score
changes can only increase loss. With c ≥ 5 the excess above 78N is
therefore at least 102·5−168+300 = 642, again impossible.

Run `python3 -B Mixed.py` in this directory. The checker verifies the score
increments, the inherited floor values and private increment, the price
inequalities and the final arithmetic for all m. The graph arguments,
ordinary pure charges and the input N ≥ 15 are separate.

## Exact test of crossing slots

[Cuts.py](Cuts.py) also verifies each mixed tuple directly. Its crossing
slot calculation uses the [Check110](../../README.md) bound cost(k,j)
and the same degree relaxation. A high of marked degree p has between
max(0,p−m+1) and p marked cut edges j, with j ≤ k ≤ j+13−p. For each
such choice charge max(cost(k,j),102j−90), adding 300 only in the
single-mixed case, where k ≥ 5 and the ordinary loss suffices before
the additional credit. Keep the minimum total by the three sums of
j, k and [k≥3]. Retain sum j = c. With t mixed slots and h mixed highs
having k ≥ 3, the 42−m pure highs have exactly r = 97−u−t slots.
Require a further l = max(0,15−h) large highs at saturation, using l = 0
for the independent deficient check. Require 3l ≤ r ≤ 13(42−m) and
l ≤ 42−m. Charge at least 78 max(l,r−2(42−m)) for those pure highs.
This relaxation need not realise any graph. Its minimum already
contradicts the budget for every mixed row.

| Saturated m | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Least bound over listed rows | 1,812 | 1,752 | 1,890 | 2,028 | 2,064 | 2,202 |

The slot calculation checks the cut lower bounds on the actual data, so
it does not need to infer any additional histogram from peeling. Outside
the sole mixed case only the original score is used. In particular
multiple marked contacts at a mixed high need not be independent.
