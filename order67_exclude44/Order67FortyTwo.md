# Order 67 · The private groups at 42 incidences

Assume the [44-high hypotheses](Order67Exclude44.md). For any safe set of ten lows, use the notation and degree constraint of [the forty-walk proof](Order67TenWalk.md). The corrected coverage satisfies **X ≥ 80**. Also, if w ≤ 42, at least eight of the ten private groups are quads. These claims concern ambient edges.

## Private incidence bounds

The checks below and [the previous restrictions](Order67FortyOne.md) yield the following.

| q | Order of W | New excluded family | Upper bound on P |
|---|---:|---|---:|
| 36 | 8 | Five triples | 24 |
| 37 | 7 | Two quads and two triples | 31 |
| 38 | 6 | Four quads | 33 |
| 39 | 5 | Six quads | 35 |

At order eight, there is at most one quad and it cannot coexist with a triple. With a quad the other groups therefore have size at most two. Without one at most four triples are possible. At order seven there are at most two quads, and in the two-quad case at most one triple. The last two lines simply count quads and bound the other groups by three.

Now X ≥ max(2q,3q−P) gives X ≥ 80 since q ≥ 36. For the statement about w we need to account for the number r of anchors with five marked singles, each having an empty private group. At q = 36 the bound P ≤ 24−2r still holds, by the same count. At q = 37, 38, 39 the respective bounds 31−3r, 33−3r and 35−3r hold. Indeed at q = 37 with two quads, r ≤ 8 and P ≤ 8+2(8−r)+min(1,8−r) ≤ 31−3r. Thus w ≥ 2q−P−r is at least 43 for q ≤ 39. At q ≥ 40, if w ≤ 42 then P ≥ 38−r. Combining with P ≤ 40−4r gives r = 0, so P ≥ 38 and at least eight groups are quads. If exactly eight, both remaining groups are triples.

## The finite check

Generate all W and all private group patterns as in the earlier checks. A triple has only three positions, with an unused position recorded as −1. A list consists of the required quads followed by the required triples, nondecreasing within each type, with repeats allowed. Require all one-group and relaxed two-group independence tests and the degree constraint at every W vertex. Each pairwise test allows every cross edge joining positions with disjoint W-neighbourhoods. A real configuration survives since the extra edges can only decrease the independence number.

For each pair in a surviving list, form the demands of the [forty-walk proof](Order67TenWalk.md). Specifically, for each independent X in W and nonempty subsets of the two groups avoiding X with total cardinality 6−|X|, require at least one edge joining those subsets. Try all subsets of the allowed cross edges and retain only inclusion-minimal choices meeting every demand. A choice is minimal exactly when each selected edge is the unique one meeting some demand. An actual assignment contains such a minimal choice for each pair.

At each group vertex its capacity is three minus its number of neighbours in W. A choice for a pair charges each vertex its number of neighbours in the other group minus one, truncated below at zero. The retained edges are a subgraph of a candidate completion, so the charges cannot exceed the capacities and no triangle is permitted. Iterate two tests.

1. Compute at each vertex the sum over pairs of the minimum charge at that vertex. Reject if this exceeds capacity. Delete any choice whose substitution for its minimum would cause such an excess.
2. An edge present in every remaining choice for a pair is forced. Delete choices containing an edge whose endpoints have a common neighbour through forced edges.

An empty list of choices is impossible. At order five only, branch on a pair with fewest remaining choices above one and repeat the tests until every pair has a single choice.

The minimal edge sets need not give the full graph. For each assignment surviving the branching, start with its chosen edges and add every further edge between groups which individually passes both of these conditions.

* Its endpoints have no common neighbour in W or through the chosen edges.
* If an endpoint has a chosen neighbour in the opposite group, it has at least one unit of unused capacity left.

This enlarged graph contains every possible completion of these choices. For every independent X in W take the available members of the groups avoiding X. Seek an independent set Y among them satisfying

    |X| + |Y| − (number of groups met by Y) > 3.

Process one group at a time, skipping it or taking any available subset of size at least two and removing the neighbours of that subset from subsequent groups. Singleton contributions can be omitted without changing the left side and omitting them never introduces adjacency. A successful search contradicts the independence bound in every completion. No claim of independence in the minimal graph alone is used.

| Order of W | W graphs | Lists passing group tests and W capacities | After iterated tests | Complete choices checked at order five | Surviving |
|---|---:|---:|---:|---:|---:|
| 8 | 3 | 0 | 0 | — | 0 |
| 7 | 9 | 20 | 0 | — | 0 |
| 6 | 15 | 107 | 0 | — | 0 |
| 5 | 9 | 147,769 | 68 | 96 | 0 |

Run with assertions enabled.

    g++ -O3 -std=c++17 fortyTwo.cpp -o /tmp/fortyTwo
    /tmp/fortyTwo | cmp fortyTwo.txt -

The output columns give order, graph index, quad patterns, all patterns, compatible pairs, lists passing group tests and W capacities, lists after iteration, and complete choices checked. The exclusions are computer-assisted and have no new Lean formalisation.
