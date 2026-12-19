# Order 31 requires at least 136 edges

Assume the H=36 host. Let Q be a single edge-minimal noncolourable
marked subgraph on 31 nonisolated vertices. Write F=2M−8·31 for its
degree excess. The [earlier bound](Small.md) gives F ≥ 22.
Here **F=22 is impossible**. This is an integer computation outside
Lean.

Assume F=22, so M=135. Use degrees in Q. Call eights light, vertices
of degree at least nine heavy, and those of degree at least ten large.
Use the [eleven-vertex drop and path rank test](Drop11.md).
Any failure to prescribe one colour on a two-edge path in a link,
even restricted to an induced subgraph of the root deletion, can omit
at most two Q vertices including the root. To see this for a path
outside the seed list, start with a minimal failure retaining its
two edges. The order bound, folded-column rank and drop test use
only the edges of that path, its common neighbour outside the
failure, and the ambient Q. In particular its root need not have
degree eight or nine.

If a light neighbour lies
outside a listed forced path, it is necessarily omitted by unprescribed
restoration. This is impossible at a nine by the adjacent-pair part
of the path test. At an eight there is at most one such neighbour u,
and every other neighbour outside the path seeing u has degree at
least ten since it survives losing the root and u. Apply this to all
the [historical seeds](../../critical_transfer/round3/Seeds.py).

## Two prices

[Nine.py](Nine.py) uses two vectors of constants A,B,C,D and signed
label prices u,v, with B,C,D nonnegative. At a root of degree d use

    A − 10⁷(d−8) + B(d−10)₊.

On edges from light to heavy add the label price at the light end
and subtract at the heavy end. For a large opposite endpoint take
u at (p,j) counting all and heavy common neighbours. At an opposite
nine take v at (p,j,k), counting also the large common neighbours k.
The checker tests every possible large mask on the surviving seeds
at both degrees, enlarging the required mask in the presence of an
omitted light as above. The lists L and N set the order of the price
entries. Every light-to-large edge receives a label in L by the check
at the light end.

At a nine subtract C per large neighbour. At each large vertex add C
per heavy neighbour. The latter sum covers all the former charges.
Similarly subtract D at a nine flagged by the simultaneous test below.
Such a flag requires a neighbour of degree at least eleven. Add D per
heavy neighbour at every vertex of degree at least eleven. Again the
total is nonnegative.

| Root degree | Price 0 rows | Maximum | Price 1 rows | Maximum |
|---:|---:|---:|---:|---:|
|8|5172|−1|5172|−1|
|9|72672|−1|72560|−3|
|10|2526|−1859665|2526|−3|
|11|5005|−1429340|5005|−13|
|12|9357|−572499|9357|−7931193|
|13|16784|−2|0|—|

At a large root try every multiset of l light labels, putting q=d−l.
For every label require j≤q and p−j<l. The sum of p−j is twice the
number of link edges among lights, bounded by twice the triangle-free
maximum. The sum of j counts link edges between light and heavy positions.
It lies between 2q−q(q−1) and (d−4)q by the minimum and maximum link
degrees. These are the only large-root constraints used here.

Price 0 has D=0. All local scores are strictly negative, whereas if

    Y = Σ (d−10)₊ ≥ 3

their sum must be at least 31A+3B−22·10⁷ = 4652548. Hence **Y≤2** and
in particular no degree thirteen occurs. Price 1 uses this and has B=0.
All its scores are strictly negative again, with lower bound
31A−22·10⁷ = 4531977 on the sum. At degree nine we only need to run
the simultaneous test when the score before the possible D deduction
is nonnegative.

| Root degree | Price 0 rows | Maximum | Price 1 rows | Maximum |
|---:|---:|---:|---:|---:|
|8|5172|−1|5172|−1|
|9|72672|−1|72560|−3|
|10|2526|−1859665|2526|−3|
|11|5005|−1429340|5005|−13|
|12|9357|−572499|9357|−7931193|
|13|16784|−2|0|—|

## When a nine must have a neighbour of degree at least eleven

Suppose otherwise for this root x. In its link H we now have exact
degrees from the chosen light, nine and ten labels. Use the
[closed-star test](Star.md) with every start v detected by the
same degree-eight and diamond tests there. Each v is deleted and
Xᵥ consists of its neighbours outside H and x. Prescribe blue on
Xᵥ in Q−v. This fails by restoration and |Xᵥ|≤7. After forcing x
out, close the omissions by the same minimum-degree rule. Keep the
p starts exhausting H. If p=0 impose nothing. Otherwise, for every
kept start the same R outside x and H, of order 21 and size

    m = 135−72+e(H)−Σ over H of (d−8),

fails the respective prescription. Write hᵥ=|Xᵥ|. The
65-edge lemma (critical_transfer/round11/Proof.md at the comparison revision) applies
throughout, since each remainder has an unrestricted good colouring
by criticality.

Follow the [simultaneous deletion argument](Small.md).
Successively remove all vertices of current R-degree at most three,
preserving each failure, shrinking the prescribed sets. Let q count
these removals and L count edges lost. There were no initial isolates,
since their spokes could have copied the spokes of x. Thus q≤2L,
L≤3q and m−L≥65. The sum of original R-degrees on the removed vertices
is at most min(2L,L+⌊q²/3⌋) by the K₄-free edge bound. A removed
vertex of original R-degree i saw at least 8−i positions of H,
hence at least p−1−i of the kept starts. The sum of the surviving
prescription sizes is at most

    h = Σ hᵥ − (p−1)q + min(2L,L+⌊q²/3⌋).

It is at least **4p**, even on a remainder of order 20 or 21. Indeed
a set of size at most three prescribes at most one edge or a two-edge
path. Colour interchange suffices for one edge. The path is in the
link of v, so a failed path would omit at least ten vertices of Q,
contrary to the same path rank test.

Among the remaining vertices there are at least

    g = max(0,⌈(8(21−q)−2(m−L))/4⌉)

of degree four through seven. Let b be the largest integer from zero
to 21−q with max(2b,4b−⌊b²/3⌋) ≤ m−L−65. No one start can permit
removal of more than b such vertices together. Indeed removing i of
them loses at least max(2i,4i−⌊i²/3⌋) edges. For that start all
unprescribed vertices of degree four through seven can be removed
together by restoration. Hence h≥p(g−b) and each original hᵥ≥g−b.

The final test is

    (p−5)g ≤ pb+2.

For a vertex of current degree five to seven, the number of starts
protecting it by prescription is at most 5+(d−10)₊, because every hit
by a start uses a neighbour outside the current remainder. For degree
four use the [four-position restoration](Star.md). A bipartition
giving the prescribed spokes one colour is possible unless the link is
a four-vertex path and both endpoints are prescribed. The starts
preventing removal therefore see the vertex and a fixed endpoint.
They form an independent subset of the nine-link by K₄-freeness,
so number at most five by the
[critical link independence bound](../../critical_transfer/round4/Path20.md).

All these removals permitted for a fixed start work together. A
successful bipartition is preserved by restricting it after earlier
removals, and an unprescribed vertex below degree eight still permits
restoration. Thus summing the lower bounds on the number of removable
vertices over starts costs at most pb. The exceptions above five sum
to at most Y≤2. This proves the final test, also trivial when p≤5.

The checker tests all q,L. If none works, the nine must have a neighbour
of degree at least eleven. If the chosen large mask is empty this is
impossible and the row is discarded. Otherwise the D deduction is
justified. Together the two prices exclude F=22.
