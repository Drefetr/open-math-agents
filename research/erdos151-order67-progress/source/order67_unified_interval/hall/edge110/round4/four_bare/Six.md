# Four bare edges at safe cap seven

**Every safe exterior six reaches at least ten distinct positions in a 25-set A with at most four internal bare edges.** This uses a K₄-free host with no safe fourteen. Safe means containing neither a triangle nor an ambient bare edge. The positions missed by the six have safe cap seven, since a safe eight there would join the six.

We prove the stronger local statement that a region with safe cap seven and at most four inherited bare edges has order at most fifteen. Suppose we could select sixteen vertices. If at most three edges are bare or two bare edges meet, deleting one suitable vertex leaves fifteen vertices with at most two bare edges, contrary to [TwoBare](../../../../active_contacts/round3/TwoBare.md). Thus there are exactly four disjoint bare edges. Every degree within the region is at most seven since every neighbourhood is safe.

## Projections

Retain all eight unmatched vertices and one endpoint of each bare edge. Each of the sixteen possible projections has triangle-free cap seven, since it contains no bare pair. Choose as core a projection with the largest edge count. For each bare edge xy with x in the core, let S consist of the core neighbours of y other than x. Switching x to y shows that the true core degree of x is at least |S|. Also |S| ≤ 6 and x has no neighbour in S by bareness.

Complete the core to a saturated K₄-free graph P. The [Caps](../../../../pure_neighbourhoods/five/Caps.md) generation covers these graphs up to isomorphism. Each search state keeps an upper graph containing all edges of a possible true graph except the designated bare edges. A triangle-free eight in any projection of this upper graph stays triangle-free after removing edges and disproves that state.

Try each x in P and each S meeting the size and core-degree conditions above, counting the degree of x outside S. Every triangle-free seven in P avoiding x must meet S in an edge, since otherwise it could join y. Remove all edges from x to S and check that the projection retaining x still has no triangle-free eight. The projection using y has already passed by the seven-set test.

The true graph on S is triangle-free by K₄-freeness at y. While S still contains a triangle, branch on deleting any of its three edges. At least one branch preserves all true edges. Check each projection after each deletion, requiring both ends of the deleted edge in any newly triangle-free eight. For the projection using y, an eight omitting y has already been checked with x available. Record the resulting rows (x, S, upper core) when no triangle remains on S.

## Combining rows

Choose four rows in increasing order of x. Intersect their upper core graphs and adjoin each y with its prescribed mask. For two pairs xy and zt, an edge yz or xt forbids both xz and yt by bareness. Otherwise allow yt whenever both masks have size below six. This can retain hypothetical edges, which only weakens the tests. Recheck the core-degree condition for every row.

At each prefix check all projections switching any subset of the pairs selected so far. The one-row case was checked during generation. For each surviving graph, count the bare edges and prescribed masks as compulsory. Temporarily delete each other edge individually. If a projection then has a triangle-free eight using both endpoints, the deleted edge is compulsory too. Reject whenever any vertex has more than seven compulsory incidences. All sixteen final upper graphs fail this degree test.

## Exact check

Compile [Six.cpp](Six.cpp) from this directory with assertions enabled.

    g++ -O3 -std=c++17 Six.cpp -o /tmp/order67-four
    /tmp/order67-four

The 736 saturated cores yield 783,118 single masks before triangle removal and 719,723 rows after branching, allowing repeated visits. In the first column of counts the selected mate indices leave enough larger indices to finish. A trial passes the second column after the degree comparison and projection tests, before its own compulsory-edge check. Only prefixes passing the latter check are extended.

| Rows | Trials | Passing projections |
|---:|---:|---:|
| 1 | 471,017 | 471,017 |
| 2 | 211,414,466 | 759,871 |
| 3 | 232,894,870 | 23,276 |
| 4 | 2,463,165 | 16 |

The computation is outside Lean.
