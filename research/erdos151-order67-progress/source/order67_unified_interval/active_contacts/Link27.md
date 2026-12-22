# Excess fourteen stops at order 26

Let Q be an edge-minimal noncolourable marked subgraph with no isolates. Use the
hypotheses of [TenPrice](../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md).
Write a for its order, E for its excess over degree eight, and g for triangles
minus edges. Then **a = 27 forces E ≥ 16**. By the existing strict density
bound this removes the last order above 26 for E = 14. The argument also gives
two uniform estimates.

* In the original prices every ten has slack at least 505.
* At maximum nine, \(76a+30g\le149E\).

Run `python3 -B link27.py` with g++ and Python assertions enabled. The optional
argument is the directory containing TenPrice.py, TenLinks.cpp and MaxLink.cpp.
The two local tests reuse their link generator and recolouring routines. All
calculations proving the claims are integral.

## Large degrees

Suppose a = 27 and E = 14, the only value below 16 allowed by strict density.
Then [rank strictness](Rank.md) gives g ≥ 1. At degree k with t triangles
write C for the sum of original mixed-edge prices. The local slacks are
\(488+1680(k-8)-104t\), plus C at eights and minus C otherwise. They are
nonnegative with total

\[
1524E-760a-312g = 816-312g \le 504.
\]

The checker repeats TenPrice's degree-ten test at threshold 3344, iterating
the pair test until stable. At t = 20 the same twin argument applies throughout.
The link is a five-cycle with every position doubled. Every surviving marking
tested there has a light position adjacent to two light twins. All such triples
are equivalent by symmetry and testing just their two incident edges suffices.
Thus no ten has slack at most 504. At degrees 12 and 13 the three respective
upper bounds of TenPrice on \(104t+C\) are already more than 504 below the
local ceiling.

At an eleven let h be its number of heavy neighbours. Each light position in
its link has degree at most four and each heavy at most seven. The latter
bound follows since its neighbourhood is independent, and deleting the
neighbourhood leaves at least four positions by the critical link bounds.
Hence \(t\le\min(26,\lfloor(44+3h)/2\rfloor)\). Each light neighbour of a
heavy position in this link costs at least 22 against the maximum price 276.
The ceiling is 5528.

* At h ≥ 3 use 26 triangles and eight charges of 276.
* At h = 2 use at most 25 triangles. At 25 both heavy positions have degree
  seven so at least six light positions pay the discount. At 24 or fewer no
  discount is needed.
* At h = 1 use at most 23 triangles. At 23 the heavy position has at least
  six neighbours. At 22 or fewer it has at least two.

Each gives slack above 504. At h = 0 the slack is at least 204, with equality
when all eleven positions have degree four. A decrease of one in t costs at
least 104 plus 132 in charges, since the sum of position degrees drops by two.
Consequently there are at most two elevens and each has some position of
degree four.

For a mixed edge let p count common neighbours and j count heavy common
neighbours. The full surviving eight- and nine-link lists of TenPrice,
regenerated with all nonnegative slacks, give two facts checked in link27.py.

* A light endpoint seeing a mixed (4,0) has another mixed (4,j) with j ≤ 2.
* No nine has a mixed (4,j) with j ≤ 2.

Thus one eleven requires another. With two elevens, both must attain slack
204, since 504−408 is less than 236. Every one of the eleven light neighbours
of either eleven must see the other. The common graph has eleven vertices
and 22 edges, forcing g ≥ 11 by [the common graph bound](Rank.md). This
contradicts the total slack.

## Maximum nine

The small-link catalogue starts with 6,591 marked rows. Its masks label
neighbours of degree nine. The checker removes 64 orbits at degree eight by
the two-star recolouring argument of
[35Independent](../../order67_exclude43/Order67Continue43_35Independent.md).
It uses only the local argument there. No earlier population restriction or
order-24 catalogue is assumed. Here are the precise relaxations.

For each job take its eight-link at v, heavy mask and optional light position r.
Delete v and, if specified, r. A good colouring of the remainder exists by
minimality. On the remaining link at v take as base those colourings blocking
all spokes if only v was removed. Otherwise require a single word at r on
the common positions agreeing in both a zero and a one with **each** possible
spoke word at v. Indeed the checker verifies that a seven-position link made
by dropping a light neighbour always permits some assignment. Freeze one such
assignment at r. Every choice at v must block both colours of vr.

Place each tested neighbour x using every compatible reverse link in the
catalogue, identifying v and its common positions, including r if adjacent.
Require the light-light codegree bound three, mixed bound four and nine-nine
bound five. A nine with no remaining light neighbour in this link can be
skipped. For each layout enumerate the colours off x in the base and on the
remaining link at x. Retain states having a legal spoke colouring at x for
which all legal spoke colourings give a base word. All realised states survive
since any reassignment changes only triangles through x.

Test adjacent x,y whenever at least one endpoint is light. Freeze colours
away from the two stars. As in 35Independent, the two partial spoke families
omitting xy lift independently. The common positions outside v may be
identified in all orders. Every partial word that admits a colour on xy
against some opposite partial word must occur in a surviving state on the
opposite side, and an actual state's word must come from the other family.
The code intersects these necessary conditions in both directions until
some position has no live state. This is enough for every job without
branching. Expanding each exclusion under all link automorphisms preserves
the actual local catalogue.

Replace the mixed-edge prices by the following values in increasing j.

| p | Prices |
|---|---|
| 2 | 4, 9, 6 |
| 3 | 0, 14, 14, 10 |
| 4 | 0, 0, 0, 18, 12 |

The remaining local slacks \(44+164(k-8)-10t\), plus the price sum at eights
and minus it at nines, are all nonnegative by direct calculation. Prices cancel,
giving total \(149E-76a-30g\). For a = 27 and E = 14 this forces g = 1 and
slack exactly four. Repeat TenPrice's endpoint iteration and multiset test
with 13 eights and 14 nines, limiting slack to four. The respective 14 and
four signatures give 4,398 and 31 totals. Exactly one pair of multisets
matches. It fails the common-neighbour compatibility test. This proves the
claim.
