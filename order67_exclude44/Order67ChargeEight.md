# Order 67 · Bounding the ambient excess by 24

Assume the [44-high hypotheses](Order67Exclude44.md). Let L be the 23 lows, all active. Use a,b,f for the counts of vertices of degrees 8,9,10 in the **ambient** graph G[L]. Write A = b + 2f, E for the number of low-high edges and z = 5a + 4b + 3f − E. The deficit z is nonnegative since ambient degrees are at most 13.

**We obtain 73A + 3f + 47z ≤ 1891.** Since A is even and 73 · 26 = 1898, the ambient graph on lows has at most 104 edges. The critical core Q is a subgraph, so its excess B also satisfies **B ≤ 24**. This uses neither the residual census nor a choice of extremal ten.

## A gain at a nine with a disjoint partner

Use the [corrected coverage argument](Order67Exclude44.md). For a safe set S of lows, w counts all incidences with highs, c counts reached highs and m counts those reached only once by a marked edge. Put X(S) = w + c − m/5. The earlier bounds at low neighbourhoods are 56, 68 and 77 respectively for inner degrees eight, nine and ten.

Call an ambient inner nine v special if there is another inner nine u nonadjacent to it with disjoint inner neighbourhood. Then the nine neighbours of v in L together with u form a safe ten-set. Indeed the original neighbourhood is safe and u has no edges to it. On adding u, each incidence with a high increases w by one and the corrected coverage c − m/5 by at most one, including when a marked single becomes multiply reached. As u has at most four high neighbours, the ten-set bound proved below gives

    X(N_L(v)) ≥ 77 − 8 = 69.

Write g for the number of special nines. Summing over low roots thus gives at least 56a + 68b + 77f + g.

## A gain at the highs

For a high h let k be its number of contacts in L, r the number of inner eights among them, n the number of inner nines, and D the sum of their inner degrees. Let c_h count the union of their inner neighbourhoods and m_h count the roots reached through exactly one contact with that contact edge to h marked. The contribution to corrected coverage is Y_h = c_h − m_h/5. We use

    Y_h ≤ 5k + 8 − r − n/4,

with the n/4 deduction waived for a nonadjacent pair of contacts of degrees at most nine with disjoint inner neighbourhoods. The following cases prove the inequality.

* For k = 0,1 or k ≥ 4 use c_h ≤ min(D,23) and r+n ≤ k.
* For k = 2 with adjacent contacts both edges to h are marked. At least 2c_h − D roots reach h just once, giving Y_h ≤ 4D/5. For nonadjacent contacts including a ten, the two inner neighbourhoods overlap in at least two vertices. Otherwise adding the second contact to the ten's inner neighbourhood would give a forbidden triangle-free enlargement in Q. Thus c_h ≤ D − 2. For a nonadjacent pair without a ten use c_h ≤ D − 1 when they overlap, and c_h = D = 18 − r in the waived case.
* Three independent contacts leave all three unreached, so c_h ≤ 20. If all three contacts have positive degree among the three, all their edges to h are marked and Y_h ≤ (3 · 23 + D)/5. With just one adjacent pair, the isolated contact is unreached and accounts for at most ten single roots. Thus Y_h ≤ (3 · 22 + D + 10)/5. In each subcase use D ≤ 30 − 2r − n.

There are at least 4b − z high incidences at nines. In a waived pair two nines must both be special. At most 4g incidences are waived this way. In a mixed waived pair one eight pays for one nine, accounting for at most 5a further waivers. Let J count all nonwaived nine incidences. Thus J ≥ 4b − z − 4g − 5a, even if the right side is negative.

Summing r gives at least 5a − z. The walk sum is at most 40a + 36b + 30f − 8z by summing each low's high degree times its inner degree. Combining the lower and upper bounds gives

    56a + 68b + 77f + g ≤ 40a + 36b + 30f − 8z + 5E + 352 − 5a + z − J/4.
    g + J/4 ≤ 444 − 16A − 4f − 12z.
    4b − z − 5a ≤ 1776 − 64A − 16f − 48z.

Substitute a = 23 − b − f and b = A − 2f to obtain the stated inequality. The key cancellation is that the extra unit at a special nine pays for up to four waived quarter-units.

## Checking the ten-set bound

The comparison graph F on the highs consists of the bare edges and one colour class from a good colouring of their marked graph. It is triangle-free and its independent sets are safe. For each anchor in the safe ten-set select a maximum independent subset among the highs reaching just this anchor by a marked edge, using the ambient graph for this selection. These groups have at most five vertices and are triangle-free. Thus the total selected number j satisfies 5j ≥ 2m. Put q = c − j. Take W to consist of all unreached highs and the selected singles. The private groups are highs reached by a single bare edge at their respective anchors. Let P be their total size. Since 2c ≤ w + P + m and w ≥ c, we have X ≥ max(2q,3q − P).

Each private group is independent because its anchor edges are bare. We have |W| = 44 − q. For any choice of i groups, an F-independent subset of W together with those groups has size at most 3+i by adding back the 10−i remaining anchors. In particular W is triangle-free with independence number at most three and no private group has size above four. A triangle-free graph on nine vertices has an independent four-set. Otherwise every degree is at most three, whereas six nonneighbours would contain an independent triple by R(3,3)=6. So every degree is three, impossible on nine vertices.

It suffices to prove P≤31,32,37 for q=36,37,38 respectively. With these bounds X≥max(2q,3q−P) implies X≥77. Thus it suffices to forbid 2,3,8 distinct private groups of order four on W of size 8,7,6 respectively.

The C++ check generates W one vertex at a time by choosing the earlier neighbours as an independent set. It tracks all independent sets and rejects extensions producing an independent four-set. For completed graphs order the vertices by nondecreasing degree and retain a lexicographically least adjacency list among the degree ties. The three orders 8,7,6 yield 3,9,15 graphs.

Represent an independent four-group by the four masks of its neighbourhoods in W, each an independent set and sorted numerically, allowing repetitions. For any independent X in W let A be the group positions whose masks avoid X. Necessarily |X|+|A|≤4. For two groups put all possible edges between positions with disjoint masks, as every actual edge needs disjoint masks to avoid a triangle. For every independent X in W and every subset U of its available positions in the first group, select all available positions in the second group avoiding the new neighbours of U. The resulting independent set has size at most five. The empty U case follows from the single-group condition. Thus any real family gives a clique under this pairwise compatibility test. Equal patterns can occur repeatedly if self-compatible, so the recursion permits loops. At each recursion step we charge its actual incidences with W against the available degree at each W vertex, initially 13 minus its degree within W. This holds since F is a subgraph of G. There is no pruning based on the number of distinct remaining patterns. This relaxation excludes all three required clique sizes. The check does not assert P≤34 at q=38.

The extension in the preceding argument is safe because no retained private vertex meets a remaining anchor, and two selected singles at the same anchor are nonadjacent. The q ≥ 39 case follows from 2q alone.

## Replay

The graph reductions use the hypotheses and prior private bounds stated in Order67Exclude44.md. The new ten-set test uses its own enumeration. Run from order67_exclude44 with assertions enabled.

    g++ -O3 -std=c++17 tenSet.cpp -o /tmp/tenSet
    /tmp/tenSet | cmp tenSet.txt -
    python3 -B chargeEight.py | cmp domainCharge.csv -

This removes 402 maximum-weight, 933 minimum-edge and 1,270 arbitrary-ten rows from domainFinish36.csv. These are overlapping conventions. The calculation is computer-assisted and has no new Lean formalisation.
