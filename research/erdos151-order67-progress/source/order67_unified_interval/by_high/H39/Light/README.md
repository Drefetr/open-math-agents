# Every nine needs a large neighbour

**Individual star lemma.** In a K₄-free edge-minimal noncolourable
witness Q on 28 nonisolated vertices of maximum degree twelve with
M ≤ 129 edges, every degree-nine vertex has a neighbour of degree at
least ten. Degrees here and the count M are in Q. This result uses no
exterior placement. It is computer-assisted and outside Lean.

The regular case at M=126 has a short separate proof below. In
particular the identity

    n₈ = n₁₀ + 2n₁₁ + 3n₁₂

at that size cannot have both sides zero. For other populations the
lemma also gives n₉ ≤ 10n₁₀+11n₁₁+12n₁₂ by counting incidences.

## Nine-link enumeration

Suppose x is a nine with no large neighbour. Write H for its link,
t for the number of edges of H, and k for the number of positions of
Q-degree eight (lights) in H. All other positions are nines by the
seven-position extension. The link is triangle-free and has minimum
degree two by criticality of the spokes. Every cut leaves at least two
uncut edges, since otherwise opposite spoke colours on the two sides
would restore x with suitable orientation. Every component of H is
nonbipartite. In fact the spokes to a bipartite component could be
deleted and restored with opposite colours across its bipartition.
Thus H is connected since two nonbipartite components would need at
least ten positions.

Run `python3 -B Stars.py` in this directory. Take any shortest odd
cycle, necessarily induced, and label it first in cyclic order. Give
the remaining positions arbitrary independent neighbourhoods on that
cycle, sorted by mask by relabelling. Try every completion on those
positions, rejecting triangles and checking the minimum degree and
every bipartition up to complementation. In each cut the number of
uncut edges after deleting v equals the original number less the
uncut edges at v. Thus the same scan tests all nine deletions.

| Fixed cycle length | Passing labellings | Minimum deletions breaking cut condition | Maximum t |
|---:|---:|---:|---:|
| 5 | 1,950 | 4 | 16 |
| 7 | 42 | 8 | 13 |
| 9 | 0 | | |

Consequently t ≤ 16 and some v breaks the cut condition. Further,
**t+k ≤ 20**. To check this last statement try every mask of k light
positions with t+k > 20. A light position has link degree p ≤ 4 by
the critical codegree bound at the light endpoint. For each such
position count its nonlight neighbours j in H. The local nine-root
inequality of
[TenPrice](../../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md)
requires 104t plus the sum of mixed prices at (p,j) to be at most
2168. No mask passes. That inequality is order-independent. A
separate check of the 61 catalogue links, using direct cuts on the
eight remaining positions, also gave at most five successful
deletions and t ≤ 16. Testing all their masks confirmed t+k ≤ 20.

## Shared remainder and the regular case

For each v in H put Xᵥ equal to the neighbours of v outside H and x.
In Q−v prescribing all edges inside Xᵥ blue fails. Otherwise restore
v with blue spokes to its neighbours in H and red elsewhere. The
former endpoints are independent by K₄-freeness and x misses Xᵥ.
Take an induced failure minimal outside Xᵥ. Every unprescribed
vertex has a strong link, meaning at least eight positions and at
least two uncut edges under every cut, by restoration as in
[Span](../Span.md). This applies to x and every surviving position
of H.

If H−v breaks the cut condition, x must disappear. Otherwise a
surviving x would have to retain all eight positions and the link
would fail strength. Once x disappears, all H disappears by
connectedness, since a neighbour in H of a missing position loses at
least two incidences. Call v a start if x is forced out. For every
start the same remainder R outside H and x fails the prescription
on Xᵥ. It has order 18 and

    e(R) = M − 81 + t + k.

By the [67-edge prescription bound](../../H38/overlap/Step126.md#prescription-bounds)
using [Boundary63](../Boundary63.md), e(R) ≥ 67. The hypotheses
hold since R is K₄-free and |Xᵥ| ≤ 6 with Xᵥ triangle-free.
**For k=0**, already e(R) ≤ 129−81+16 = 64, a contradiction.
Even the imported 65-edge theorem suffices here. This excludes every
all-nine star, in particular the 9-regular case without assuming any
light position.

## Neighbours of both degrees

Now 19 ≤ t+k ≤ 20 and e(R) ≤ 68. Every position v must be a start.
Indeed if x survives, each of the other eight positions must survive,
so every neighbour of v in H must have Q-degree nine. Write r for
their number. The surviving eight-link H−v then contains at least

    k + r − [v is light]

positions reduced to degree eight in the minimal failure. They are
unprescribed, as is the centre x. Thus their induced graph in H−v
has maximum degree one by the all-light diamond exclusion in
[Path19](../../../critical_transfer/round3/Path19.md). That restoration
uses only these unprescribed stars. The strong eight-link has at most
twelve edges and maximum degree four by the seven eight-link catalogue.
Thus t−r ≤ 12, giving k+r ≥ 7 and at least six forced lights.
Seven or more are impossible, since each of them needs a neighbour
outside the forced lights by minimum link degree two and a single
remaining position could meet at most four. With exactly six, k+r=7
and t−r ≥ 12. Yet at most three edges are internal to the six and
at most eight others touch the remaining two positions. This is a
contradiction.

Finally every vertex in R has positive R-degree, since an isolate
could copy the spokes of x in an extension. A vertex of degree at most
three can be removed for every start, preserving failure with the
restricted prescription. Its triangle-free link is bipartite. If the vertex itself is
prescribed, its prescribed neighbours are independent and a bipartition
placing those neighbours together is possible on at most three vertices. A vertex of R-degree four through
seven misses at least one start by the Q-degree ceiling twelve and
is therefore removable for that start. Such a removal costs too much
by the 67-edge bound. Hence the only possible deficiency below eight
is degree one and requires e(R)=68.

Two degree-one vertices cannot be adjacent. If their Q-degrees are
p ≤ q then they have at least p+q−2−9 ≥ p−3 common neighbours in
H, exceeding the codegree cap p−4. Nor can two nonadjacent ones be
removed since that loses two edges. Remove the sole degree-one
vertex if present. This leaves no isolate and no degree below eight,
by the same restoration tests on the smaller remainder, now with
67 edges. But 17 vertices would need 68 edges. With no removal, 18
vertices of minimum degree eight would require 72. This proves the
lemma.

## Scope of the adjacent-light method

This is a separate diagnostic. No ledger entry uses it. The
[light-triangle theorem](../../../critical_transfer/triangle_extension/README.md)
at order 28 and M≤126 gives strong remaining links upon deletion
of a light triangle. It does not directly forbid that triangle.
Even granting triangle-freeness of the light graph, the
[adjacent-light calculation](../../../critical_transfer/adjacent_light/README.md)
at order 30 cannot be applied unchanged. The projection onto the
common spokes is local, but the omission price at 28 becomes

    1524(2M−224−8k+2R) + best(c) − 760(25−k) − 312.

At M=126 this increases the order-30 M=133 expression by 4568
for identical omission data. For k=5,6,7,8 and the corresponding
R=7,10,14,18 with all three caps k−1, the upper bounds become
3700,1412,2172,2932. These signs do not exclude those omissions.
We use no matching or independence assumption on the lights.
The [individual certificate](../Lower/README.md) treats the entire
126-edge case at once, including links containing light triangles.
