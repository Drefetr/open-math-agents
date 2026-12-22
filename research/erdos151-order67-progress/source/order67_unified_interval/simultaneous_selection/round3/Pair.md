# Two inactive lows are impossible at original H = 33

Under the computer-assisted hypotheses of [RoundTwo](../transition/RoundTwo.md),
the noncolourable branch at original H = 33 has **a ≤ 31**. This argument
removes original IDs 424 and 425 in [Original5](../transition/Original5.csv).
It excludes the parents themselves and hence every signing and completion
from either one.

## Inputs and choice of host

By [Pages](../transition/Pages.md) the only open a = 32 cases have
critical and induced marked excess E = e₀ = 18, shortfall D₀ = 22 or 23,
and four or five marked crossings. Every critical witness spans A, so
deletion of any active vertex admits a good colouring. Use [Boards](Boards.md)
to pass to its auxiliary host. In what follows all unprimed graph data
refer to this **33-high auxiliary host**. Its D can be smaller than D₀,
but it too must have D in {22,23}. The two inactive lows u,v have a marked
edge. High vertices have no marked edges to each other, and any marked
high-to-inactive incidences at a given high consist of both spokes to u,v.
The host is completed among highs. The number m of marked edges between
A and the exterior O is at most five.

We use the inherited contact, clipping and grouped incidence rows of
[Layer](../transition/Layer.md), [Normal](../transition/Normal.md)
and [Pages](../transition/Pages.md). They refer to this host, including
its original bare-degree classes. The comparison below adds two new
rows. It requires neither a claim about promotions nor equality in a
completed X bound.

## Keep uv twice and omit all high-to-inactive marked spokes

For each x in A form two graphs on the 66 remaining vertices. In both
keep every surviving bare edge and uv. Keep no marked edge from a high
to u or v. In A take complementary colours from a good colouring after
deleting x. Split every surviving marked crossing between the two graphs.

Here is why the split can be made. The conflict graph on the m crossings
joins two when they lie in a common triangle. It is triangle-free by
K₄-freeness. In the bipartite case put one part in each graph, using the
same parts even if deletion removes positions. Otherwise all five
positions form a five-cycle. Every step along that cycle changes one
coordinate of a crossing in O × A. Two consecutive steps changing one
coordinate cannot return immediately to the first position. If both
coordinates change, one changes exactly twice, the other three times.
The three steps in the latter coordinate form a triangle in its factor
graph, so the two steps in the former coordinate must be separated to
avoid a repeated crossing. The longer intervening block has two steps.
Together with the third step these give adjacent endpoints in the same
row or column, a conflict chord, impossible.

Thus the cycle is in one row or one column. A column is impossible. The
exterior marked graph consists of uv and page spokes. Its only cycles
are triangles and four-cycles. In one row all mixed triangles have an
active chord. Use the original good colouring after deleting x on these
crossings as well, with one colour in each graph.

In either case each surviving triangle has one or two selected edges in
each graph. For an exterior triangle its only selected edge is uv. Thus
each graph is triangle-free and its independent sets are safe in the
33-high host. In particular the independence number is at most thirteen.
This construction does not require a new host where uv becomes bare.
It works even when both spokes of a page belong to other triangles.

## Pricing the singleton comparisons

Label edges by their multiplicity across these comparisons, before
deleting x. Give bare edges and uv weight two, all marked edges meeting
A weight one, and all remaining edges weight zero. These weights are
independent of x. With b,h the initial bare and marked degrees, r,j the
corresponding degrees into A, the counts of double and single incidences
are

| Vertex | b′ | h′ | Double into A | Single into A |
|---|---:|---:|---:|---:|
| Active | b | h | r | j |
| High | b | j | r | j |
| Inactive | b+1 | j | r | j |

Write w′ = 2b′ + h′, W′ = Σ w′. Use the full and exterior-root sums in
[Weighted](../../active_contacts/Weighted.md) and
[Exterior](../../active_contacts/Exterior.md). In each graph with
edge count M and degree function d, the slack at y is

    M − Σ_{z adjacent to y} d(z) − T₁₂(65 − d(y)) ≥ 0.

This follows by deleting the closed neighbourhood at y. Both summed
upper bounds on twice the slack apply verbatim using the effective
counts. The full sum minimises the pair of degree costs at fixed residual
width. The exterior sum minimises the neighbour costs by first assigning
single exterior incidences to the smaller of the two degrees as far as
possible. The multiplicities of non-neighbour, double-neighbour and
single-neighbour deletions remain 32 − [active] − r − j, r, j.

For clarity, the lower bounds subtracted from both sums still hold as
follows. Charge only vertices y with h′ = 0 and r > 0. All are exterior.
Their double neighbourhood N is independent in the positive-weight
support. For a high it consists only of old bare neighbours. At an
inactive low the extra vertex is the other endpoint of uv, which sees
no old bare neighbour of y. Let n = 32 − r and

    C = W′/2 − Σ_{z in N} w′(z) − 2T₁₂(66 − b′).

A deletion in A ∩ N gives total two-graph slack exactly C at y, hence
C ≥ 0. For a deletion x in A outside N this slack equals

    C + 2(T₁₂(66 − b′) − T₁₂(65 − b′)) − w′(x) + w′(x,N),

where the final term is the sum of incident weights to N. On A we
have 18 − w′(x) ≥ k(x) − 8 for critical degree k. Every critical edge
incident to A ∩ N goes to A outside N and retains weight one. Thus
summing 18 − w′(x) + w′(x,N) over those n outsiders gives at least
E + 8r = 18 + 8r. When y was already pure, the additional term
2 max(0,2n − β) from Layer still applies because all old bare contacts
retain weight two. For **new** double-only vertices use no such extra
term. This proves the coefficients in Pair.py, including the undo
operation when Layer.pay would have used the stronger contact term.
The two rows give separate upper bounds on the same payment.

## Certificate

Run from this directory with assertions enabled, Python 3.10+ and g++.

    python3 -B Boards.py
    python3 -B Pair.py

[Pair.py](Pair.py) uses the Pages column builder at U = 1368. It sets
the objective and target to zero, so no triple-selection estimate is
needed. Keep the stated high restrictions, at most five marked contacts
into A at each exterior vertex and at most five in total on the highs
(ext). The bookmin row requires at least one common neighbour of u,v,
since uv is marked. [Pair.json](Pair.json) gives one set of integer
multipliers for both cuts. The inherited Residual.compute checks signs
and adds each positive column error times the corresponding family
mass bound at scale 10⁸. The resulting upper bounds on a nonnegative
quantity are as follows.

| D in the auxiliary host | Corrected numerator |
|---:|---:|
| 22 | −124467733895 |
| 23 | −162057732337 |

Both possibilities fail, regardless of which D was originally present.
This uses the historical project inputs and the graph arguments above.
It is a computer-assisted exclusion outside Lean.
