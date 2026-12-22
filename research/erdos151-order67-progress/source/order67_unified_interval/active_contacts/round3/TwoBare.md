# Two bare edges at safe cap seven

In a K₄-free host, keep the ambient bare labels. A set is safe if it has no triangle and no bare edge. **A region with safe cap seven and at most two internal bare edges has at most 14 vertices.** Consequently, for any 25-set A with at most two internal bare edges in an order-67 safety obstruction, every safe exterior six reaches at least eleven distinct positions of A. Indeed the positions it misses have safe cap seven.

## Four ways to remove the bare edges

Suppose a region on 15 vertices satisfies these hypotheses. A vertex covering all bare edges would leave fourteen without a bare edge. By the [extension check](../../pure_neighbourhoods/five/Caps.md), the omitted vertex would need four bare contacts there. Thus exactly two disjoint edges are bare. Label them xy and zw. All degrees within the region are at most seven, since each neighbourhood is safe.

Delete y and w, leaving a core of order 13. It has triangle-free cap seven. So do the three other projections that retain the eleven vertices outside the two edges and one endpoint of each edge. Any supergraph of a projection still has no triangle-free eight. This monotonicity allows us to keep extra edges while imposing necessary tests.

## Single omitted vertex

Complete the core to a maximal K₄-free graph P. The saturated graph generator of [Caps.cpp](../../pure_neighbourhoods/five/Caps.cpp) covers every such P up to isomorphism. For each x in P try every possible set S of neighbours of y in the core other than x, including the empty set. It has size at most six. Every triangle-free seven in P avoiding x must meet S in an edge, by adjoining y.

Remove the edges from x to S because xy is bare. This cannot produce a triangle-free eight through x. In the graph with x replaced by y the preceding seven test already gives the cap. The true graph on S is triangle-free by K₄-freeness at y. Whenever there is still a triangle on S, branch on removing each of its edges. At least one branch retains every true edge. After each removal test both projections for a newly triangle-free eight containing both endpoints. For the projection using y, an eight avoiding y has already been checked without y. Keep the resulting upper graph when no triangle remains on S. Repeat this same search for every possible mate, so it also covers z and the corresponding mask T for w.

## Combining the two rows

Take all pairs of rows on P with x preceding z. Intersect their upper graphs on the core. If z belongs to S or x belongs to T, remove xz and forbid yw, since either of those edges would complete a triangle containing a bare edge. Otherwise allow yw whenever both S and T have size at most five, keeping it even if its presence is only hypothetical.

Check for a triangle-free eight in the core, then in each projection replacing one endpoint, and finally in the projection replacing both. In the middle tests only an eight containing the replacement needs checking. In the last test only an eight containing both replacements still needs checking. The bare edges xy and zw are absent throughout, as no projection contains either pair.

At each surviving upper graph delete each edge individually and check all four projections again. If any acquires a triangle-free eight then this edge is compulsory in every realisation below the upper graph. Sum the compulsory incidences and add the two bare edges. Each of the eleven surviving rows forces some degree at least eight, a contradiction.

## Exact check

Run from this directory with assertions enabled. The first command pair also verifies the imported extension test.

    g++ -O3 -std=c++17 ../../pure_neighbourhoods/five/Caps.cpp -o /tmp/order67-caps
    /tmp/order67-caps
    g++ -O3 -std=c++17 TwoBare.cpp -o /tmp/order67-two-bare
    /tmp/order67-two-bare

[TwoBare.cpp](TwoBare.cpp) regenerates the following counts. Branches may occur more than once.

| Saturated cores | Single masks before triangle removal | Single rows | Pairs passing core | Pairs passing both single replacements | Pairs passing double replacement | Passing degree |
|---:|---:|---:|---:|---:|---:|---:|
| 1,316 | 317,484 | 16,304 | 251,981 | 8,221 | 11 | 0 |
