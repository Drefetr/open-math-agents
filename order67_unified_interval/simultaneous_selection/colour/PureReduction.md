# Signing with the high count fixed

A useful reduction applies to both branches, even when no global signing
assumption is made. Start with the original bare/marked labels. At a high
vertex $x$ with positive marked degree and bipartite marked link, look for
a bipartition $(U,V)$ of the link in which every member of $U$ is either
high or has bare degree at most four. If found, keep the spokes to $U$,
remove the spokes to $V$, and remove **all** formerly marked nonspokes
that now lie in no triangle. The last step deletes edges that have already
ceased to belong to triangles, so it cannot destroy another triangle.

Every removed triangle contained $x$ and its two other vertices belonged to
opposite parts. Consequently it contains a surviving spoke to $U$, now bare.
All old bare edges remain bare. Thus any safe set after the operation was
safe before it. The only new bare edges are the spokes to $U$, so the high
set is unchanged. This uses that all vertices of $U$ are distinct and each
low among them has bare degree at most four. The marked graph is a
subgraph of the previous one, preserving colourability when it held.
Moreover every edge-minimal noncolourable subgraph survives unchanged.
Indeed its minimum degree is at least eight, so it omitted the high $x$,
and each of its edges belongs to an internal triangle, unaffected by the
operation. Minimality of a subgraph is intrinsic to that subgraph, so no
new minimal noncolourable subgraph appears.

Repeat until impossible, decreasing the number of marked edges each time.
In the resulting host every bipartite nonempty high link has at least two
positions of bare degree five. Otherwise one part avoids all such positions.
In particular a high of marked degree two, three or four has at most $h-2$
marked high neighbours, since its link is triangle-free and bipartite.
If the link is disconnected, failure of the reduction requires a component
with a bare-degree-five position in each part. For two spokes both endpoints
have bare degree five. Adding bare edges between existing highs with no
common neighbour afterwards preserves these properties.

## Colourable consequence

Let $Y=\sum_{v:h_v=0}(b_v-9)_+$ on this reduced graph. Then
$$
91Y\ge231(67-H)-160H.
$$

This is a statement of existence of a reduced host at the **original**
high count. The value of $Y$ need not be preserved.

To see the bound, apply ColourSelection.md to the reduced host and keep
$10/52$ of the repainting gain. At an exterior vertex add only
$10(h-7)_+/4$, and at a nonstar centre with $b=9,h=4,j=0$ deduct ten.
For $b\ge8, 2\le h\le4$ the insertion count $j$ is at most $h-2$
by the reduction. The maximum low score is $-231/2$. Every mixed high
has score at most 80 and every pure high has score at most
$80+91(b-9)_+/2$. Summation proves the claim. Run
`python3 -B PureReduction.py` for the exact finite check and the underlying
colourable replay.

| H | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Lower bound on Y |42|37|33|29|24|20|16|12|7|3|

For example a colourable obstruction at 33 highs yields a reduced one
with at least eight pure vertices of bare degree at least ten.
