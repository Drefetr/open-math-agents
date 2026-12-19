# A sparse complement of the light vertices

Under the Round 4 link and rank inputs for M = 108, 109, 110, the order-25 obstruction Q has **at least 13 vertices of degree at least nine**. Every triangle-free induced subgraph of Q has at least 24 edges in its vertex complement. Consequently, if precisely 13 vertices are heavy, the 12 degree-eight vertices span at least 96 + 24 − M edges. All degrees and edges in this note are in Q.

## A colouring criterion

For a K₄-free graph R choose at most one neighbour as head at each vertex. Make each chosen edge red and all other edges blue. Require no monochromatic triangle and, for every blue edge xy with both heads defined, require a triangle among x, y and their heads. Call this a successful choice.

If R is induced in Q and the remaining vertices X induce no triangle, a successful choice contradicts noncolourability. Use the [pivot-free extension](../TenPrecolour.md). Colour X blue. Colour an edge from x in R to u in X blue precisely when the head of x exists and sees u. An all-blue triangle with two vertices in X would complete a K₄ with a head. An all-blue triangle meeting X once would put the triangle guaranteed by the choice into a neighbourhood. A red edge inside R is chosen by an endpoint, so a common neighbour in X has a blue edge to that endpoint.

A vertex in no triangle can be removed before finding a successful choice. Give it no head on restoration. A vertex whose link has a vertex adjacent to all others can likewise be removed. Point it at that link vertex. This hits all new triangles, and every new blue edge already sees a triangle among its endpoints and the new head. In particular any vertex of degree at most two can be removed.

## Sparse graphs

The following are sufficient for a successful choice in a K₄-free graph with m edges.

1. At most 11 vertices and m ≤ 24. At m = 25 this also holds if there are at least twelve triangles.
2. Twelve vertices, m ≤ 25 and at least 4m − 88 triangles.
3. Any number of vertices and m ≤ 23.

For the first assertion use induction on order. A removable vertex reduces to the previous order, since deleting an isolate preserves the triangle count, and any other deletion drops the edge count. Below order four a removable vertex exists. The remaining cases through order eleven are checked directly by [Sparse.cpp](Sparse.cpp). As a separate cross-check, [Sparse.py](Sparse.py) reads the 1,001 exceptional codes from the [eleven-position census](../../../order67_exchange45/README.md). The minimum edge count is 25, attained only by 27941767754717384 with ten triangles. The proof no longer needs coverage of that census.

For the second assertion any removable vertex reduces to the first case. At m = 25 a nonisolated deletion leaves at most 24 edges and an isolate deletion retains at least twelve triangles. Thus assume minimum degree three, every vertex in a triangle, and no link with a vertex adjacent to all others. [Sparse.cpp](Sparse.cpp) verifies the remaining cases. In particular at m = 23 a twelve-vertex graph with these properties automatically has the required four triangles. This proves the third assertion through order twelve. A smallest counterexample of higher order would satisfy the same degree and link conditions and thus have at most 15 vertices. The same enumeration checks orders 13 through 15 at m ≤ 23.

## Applying the criterion

Call degree-eight vertices light and all others heavy. Use the output of [Links.cpp](Links.cpp), which depends on the prescribed-path and reverse-incidence arguments of this round. [Sparse.py](Sparse.py) checks the following facts on the light rows. Each light vertex has at most three light neighbours and at most twelve link edges. Each light-light edge has only heavy common neighbours, and it has three of them unless there are two and the light end in this row has only one light neighbour. Both ends obey the test. In particular the set L of light vertices is triangle-free.

Write l = |L|, a = e(L), m for the number of heavy-heavy edges and t for the number of all-heavy triangles. Summing degrees on L gives

    m = M − 8l + a,     2a ≤ 3l.

By the third assertion m ≥ 24, excluding l ≥ 14. For l = 13 we have m ≤ 25. Write q for the number of light-light edges with just two common neighbours. These edges have disjoint ends of light degree one, so 4q ≤ 3l − 2a. The link edge sum on L counts each triangle meeting L once, with an extra count for each of the 3a − q triangles meeting it twice. Thus [strict rank](Rank.md) gives

    t ≥ M + 1 − 12l + 3a − q ≥ 4m − 88.

For the last step use q ≤ 19 − a when l = 13, then substitute a = m + 104 − M and M ≤ 110. Assertion 2 gives the contradiction. At l = 12 the lower bound on a now follows from m ≥ 24. The same 24-edge bound applies after moving any heavy vertex with independent light neighbours into L.

## Enumeration details

List all nonincreasing degree sequences of length n, sum 2m and entries in [3,n−1]. Decide the upper triangle of the adjacency matrix row by row. Each row selects a subset of the later vertices needing further neighbours. Include every vertex that needs all its remaining possibilities. Reject when an edge closes a K₄. Adding an edge from k to a later vertex x counts as new triangles exactly the common neighbours earlier than k. The last edge of a K₄ would have two adjacent such common neighbours.

In each orbit of permutations preserving degrees take a lexicographically maximal adjacency matrix, reading rows and columns from index zero upward. When two equal-degree future vertices agree on all earlier rows, the current row cannot give just the later one a neighbour here. Also two completed equal-degree rows, ignoring their own two columns, must appear in descending lexicographic order. Both tests follow by transposing those two vertices. These necessary tests can leave multiple copies.

After a row, let P be the unprocessed vertices still needing neighbours. All new edges will be within P. Test completed links with at most one neighbour in P for removability. A future vertex already at its final degree has only processed neighbours and its link is also decided. Any degree-three vertex already in two triangles will be removable because its final K₄-free link is a path. For an upper bound on future triangles, a processed vertex with r neighbours in P contributes at most ⌊r²/4⌋ by triangle-freeness of its link. Triangles wholly in P number at most the product of the three balanced part sizes by the K₄-free triangle bound. To see this last bound, among maximisers on P maximise also the number of pairs with identical open neighbourhoods. If two nonadjacent vertices have different neighbourhoods, their two classes of identical neighbourhoods have no edges between them. Copy the class with more triangles per vertex onto the other class, breaking a tie either way. This preserves K₄-freeness, does not decrease the triangle count and increases the secondary objective. Hence the maximiser is complete multipartite with at most three parts.

For each surviving matrix the search branches on an unhit triangle, choosing a direction for one of its edges. A separate check rebuilds the red graph from the heads, tests both colours on every edge and checks the triangle requirement for every relevant blue edge. Only positive witnesses are used.

## Replay

From this directory use Python 3.11+, GCC and assertions enabled. Let work be a fresh scratch directory. The first three commands can be shared with the other Round 4 checks.

    python3 -B ../round3/Seeds.py "$work/seeds"
    g++ -O3 -std=c++17 Links.cpp -o "$work/links"
    "$work/links" "$work/seeds" "$work/small" "$work/raw"
    python3 -B Sparse.py "$work/small"
    g++ -O3 -std=c++17 Sparse.cpp -o "$work/sparse"
    "$work/sparse"

The eleven-position input is external to this enumeration. For an independent replay follow the census mode of [the exchange checker](../../../order67_exchange45/README.md).

The light-row counts are 508, 758 and 766 by ascending M. The new search counts include repeated labellings.

| Order | Degree sequences | Search nodes | Verified matrices |
|---:|---:|---:|---:|
| 12 | 265 | 131,524,256 | 2,669,731 |
| 13 | 26 | 6,031,836 | 152,698 |
| 14 | 8 | 169,088 | 3,387 |
| 15 | 1 | 741 | 18 |
