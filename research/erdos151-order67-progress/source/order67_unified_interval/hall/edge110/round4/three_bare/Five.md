# Contact bounds for five and for large independent sets

Use the reduced order-67 hypotheses of [edge110](../../README.md) with
25 active vertices A, induced marked excess 20 and three ambient bare
edges inside A. For an exterior vertex let k be its number of contacts
in A, counting both labels. Keep all ambient edge labels under restriction.

## Five contacts

Any safe exterior five reaches **at least five distinct vertices of A**.
Otherwise the missed region Z has at least 21 vertices. Every safe set
in Z can be adjoined to the five, so Z has safe cap eight. Deleting one
endpoint of each internal bare edge leaves at least eighteen vertices
without a bare pair. This contradicts the final theorem of
[Caps](../../../../pure_neighbourhoods/five/Caps.md), which bounds the
whole region by nineteen whenever it contains such an eighteen-set.

At equality in total contacts the five positions are distinct and
privately reached. Every spoke is bare, since the endpoint of a marked
spoke could be added back to Z without invalidating the cap-eight
argument. The only edge across the resulting region and the five would
be marked, so could create neither a bare pair nor a triangle. Also
the three internal bare edges must be disjoint and contained in Z.
A cover of size at most two would again leave eighteen without a bare pair.

## A strict bound at ten or more labels

For any safe exterior set T with all k at most three write
$D_T=\sum_{y\in T}(3-k(y))$. This quantity is local to T and independent
of the catalogue variable D. At size at least eight it is at most seven
by the eight-label bound in [Eight](Eight.md). Indeed eight positive
summands are already impossible, so all positive summands fit in one
eight-set.

If T has at least ten vertices and at most six labels of weight below
three, then **$D_T\le6$**. Suppose equality held at seven. Choose any
two labels of weight three together with every positive summand,
filling to eight from T. By
[Eight](Eight.md), all seventeen contacts here are bare and have
distinct endpoints. Thus the contact triples of the weight-three
labels are pairwise disjoint, and each misses every other label.

Each triple is independent by bareness. Of the at least six pairs of
triples at most three can have a bare edge crossing between them, since
there are just three such edges in A. Drop the owners of two triples
having no such edge and restore all six endpoints. They form a bipartite
graph with no bare edge and have no contact with any retained label.
This gives a safe set of size at least fourteen.

In the weighted recursion a sufficient condition for this test is
`total >= 10 && tw == 3*total-7 && h[3] >= total-6`.
The counted neighbours alone supply at least `total-6` threes, even
when the fixed prefix has an unknown weight distribution.

## Transfer to independent fives

Use the exterior comparison graph of
[Weighted](../../../../active_contacts/round3/Weighted.md). Its
independent sets are ambient-safe and each vertex has degree at most
$13-k$. Assume there are no vertices of weight zero. Put
$J=\sum_{y\in Y}(k(y)-3)_+$. Then any independent five costs
**at least six** under either of these conditions.

* Every independent six costs at least eleven and $J\le8$.
* Every independent six costs at least ten, every independent seven
  costs at least fourteen and $J\le3$.

Indeed an independent five of weight five must consist of five ones.
Among the 37 outside vertices, those of weight at most four must see
the five in the comparison graph, since adding one would cost at most
nine. Let P count outside vertices of weight at most three with exactly
one neighbour among the five. The five have at most 60 incidences.
For each outside vertex of weight four allow one unit off a demand
of two incidences, and for each of weight at least five allow two.
These allowances sum to at most J. Thus
$P\ge 2\cdot37-60-J=14-J$.

Vertices counted by P with the same neighbour are mutually nonadjacent
by triangle-freeness. In the first case two of them together with the
other four ones would be an independent six costing at most ten.
This gives $P\le5$. In the second case three of them with the other
four ones would be an independent seven costing at most thirteen.
This gives $P\le10$. Either bound contradicts the required minimum.

These deductions are outside Lean.
