# Larger independent families from the simultaneous deletion floor

Let P be the pure vertices of bare degree at least ten in the reduced obstruction and n their number. Their ambient degrees are the weights. Use the [new contact and deletion floors](../../active_contacts/Stability.md), in particular X≥72. The following rows give independent families in P.

| X at least | 72 | 73 | 76 | 78 | 80 | 83 | 84 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Combined weight at least W | 72 | 73 | 74 | 75 | 76 | 77 | 78 |

The number of roots in this table is **six, seven or eight**. The [fixed six](Six.md) of weight at least 66 is a separate conclusion. At n≤22 there is always a six or seven meeting the displayed bound. At n≥28 use eight directly. At every n this gives a high-weight family subject to the residual tests. In particular at H=42 the guaranteed weight is 75, rising to 76 at E=18 and 77 at E=20, and to 78 throughout E=22 through 30 by [stability.csv](../../active_contacts/stability.csv).

## Proof

The graph on P is triangle-free. Use the Ramsey upper bounds in [Six](Six.md) together with R(3,7)≤23 and R(3,8)≤28 as in [SevenExchange](SevenExchange.md). At n≥28 eight suffice. At n≤22 any independent seven weighs at least 91−(4n−X), by charging the total shortfall from thirteen, enough for each row. Thus on failure either

* 18≤n≤22 and the independence number is at most k=6, or
* 23≤n≤27 and the independence number is at most k=7.

Here n≥18 follows even just from X≥72. In either case the maximum internal degree is at most k, by triangle-freeness. In the second case also check directly for a heavy six.

Replay `python3 -B Weight.py`. A population p counts weights 10 to 13 in order. Use bonus weight minus ten. The routine `force` uses the recurrence proved in Six with the degree cap replaced throughout by the indicated uniform limit. Using a limit k for the search for k vertices is justified by the independence bound. The same limit remains valid in every subset during this forcing test.

The outer predicate `possible(p,k,t)` tests necessary conditions for independence number at most k with no independent k of bonus at least t. Reject by Ramsey or the preceding forcing test. For each occupied bonus i, the internal neighbour counts h form an independent set of size at most k. At size k the bonus is below t. After removing the root and its neighbours, the remaining population g has independence number at most k−1, and there is no independent (k−1)-set of bonus at least t−i since adding the root would work. Thus the degree must be at least n−R(3,k), and we recursively test `possible(g,k−1,t−i)`. The decrease of the degree cap is justified here by extension at the root.

For every bipartition of the four bonus classes, bound the number of edges crossing it from each side. Sum the minimum and maximum over surviving h at each type, with multiplicity the population of that type. The two intervals must meet. The seven masks suffice up to exchanging sides. These tests only reject impossible cases. The replay checks all histograms at each floor, using t=W−10k, and finds no exceptions.
