# Order 67 · Forty walks from each ten

Assume the [44-high hypotheses](Order67Exclude44.md). **Every safe ten-set of lows has at least 40 incidences with the highs. Equality requires four private bare neighbours at every anchor.** In particular the neighbouring weight of every core ten satisfies s ≤ 10. At s = 10 all ten neighbours are nines.

## A degree constraint on all private groups

For any such set S use the high comparison graph F and marked-single selection of [the ten-set proof](Order67ChargeEight.md). Write w for the incidence count, c for the number of reached highs, m for the number reached once by a marked edge, j for the number of selected marked singles, and q = c−j. The unreached highs and selected singles form W of order 44−q. Each private group consists of highs reached once by a bare edge at its anchor in S. They are independent in F. Let P be their total size.

For any i groups an F-independent set in their union with W has size at most 3+i. The 10−i omitted anchors extend it safely. Indeed F-independent sets are safe, no private vertex meets an omitted anchor, and every selected single has only one anchor contact. At each anchor the selected singles are independent even in the ambient graph. Thus the extension introduces no bare edge or triangle. In particular a group has size at most four. Call a group of four a quad.

For **any** high x write d_W(x) and d_A(x) for its F-degrees into W and a private group A. Then

    d_W(x) + Σ_A max(0,d_A(x)−1) ≤ 3.

Take just the groups where x has positive degree. Its F-neighbours in those groups and W are independent because F is triangle-free. Subtracting the number of groups from the preceding independence bound gives the inequality. The sum may also be restricted to any subfamily.

## Counting incidences

Let r count anchors with five marked singles. They have no private neighbours. The earlier marked-single estimates give m ≤ 2j+r and w ≥ 2c−P−m, hence w ≥ 2q−P−r. With at most k quads, P ≤ 3(10−r)+k. Since W has independence number at most three we have q ≥ 36.

| q | Bound on number of quads | Lower bound on w |
|---|---:|---:|
| 36 | 1 | 41+2r |
| 37 | 2 | 42+2r |
| 38 | 4 | 42+2r |
| 39 | 7 | 41+2r |

The first two lines use the earlier ten-set check. The last two are proved below. If w ≤ 40 then 40 ≤ q ≤ c ≤ w, so equality holds throughout. All 40 incidences are bare singles since any marked single would allow at least one selection. Each anchor therefore has four private neighbours.

When S is the neighbourhood of a core ten it is also its full ambient low neighbourhood, since the ambient inner degree is at most ten. This is a safe set. The ambient degree bound 13 gives w ≤ 50−s. Thus s ≤ 10. At s = 10 every anchor has four high neighbours, so its core degree is at most nine. Their total weight ten requires all ten to be nines.

## Finite check

Enumerate all triangle-free graphs on six and five vertices with independence number at most three by adding vertices with independent earlier neighbourhoods and rejecting independent four-sets. As in tenSet.cpp, retain nondecreasing degree order and the least adjacency list among ties. The two orders give 15 and 9 cases respectively.

For each W use the quad masks and pairwise compatibility test from the earlier ten-set proof. Each quad vertex has an independent neighbourhood in W. A pattern stores its group's four masks in sorted order, allowing repetitions. Require independence number at most four on W and this quad. Every W vertex therefore sees a member of the quad. In fact there are at least |W|+1 incidences. With only |W|, two W vertices share their unique neighbour by pigeonhole. They are nonadjacent by triangle-freeness, so those two plus the other three quad members contradict the independence bound.

For two patterns allow every cross edge between vertices with disjoint masks. All actual edges must be among these. Require independence number at most five on this augmented graph together with W. Search nondecreasing lists of K pairwise compatible patterns, allowing repeats when self-compatible. Use K = 5 at order six and K = 8 at order five. For each y in W, at most K+3−d_W(y) incidences with these groups are possible by the degree constraint. Reserve at least one per remaining quad at each W vertex and at least |W|+1 per remaining quad in total.

For a list passing these capacities apply the degree constraint at the 4K quad vertices. There are 12K units available. Deduct once each incidence with W. For each pair A,B try every subset of the allowed cross edges. For every independent X in W and nonempty subsets of A and B avoiding X with total size 6−|X|, some cross edge must join the subsets. This checks independence number at most five, since the individual quad constraints already hold. Over the passing choices take the minimum of

    Σ_{x in A} max(0,d_B(x)−1) + Σ_{y in B} max(0,d_A(y)−1).

Deduct this minimum for every pair. A real configuration could not have a negative remainder. Different pairs may use inconsistent choices, which only decreases the deduction.

No five-quad list passes the W capacities for six vertices. For five vertices 47 eight-quad lists pass the capacities, all with W a disjoint edge and three-vertex path. All have a negative remainder. The output columns are order, graph index, quad patterns, compatible pairs including loops, lists passing W capacities, and whether a list survived.

Run with assertions enabled.

    g++ -O3 -std=c++17 tenWalk.cpp -o /tmp/tenWalk
    /tmp/tenWalk | cmp tenWalk.txt -

The result is computer-assisted. It has no new Lean formalisation.
