# An order-30 witness requires at least 132 edges

Use the reduced H=37 host and an individual edge-minimal noncolourable
marked graph Q on the 30 lows. All degrees, links, triangles and
neighbour labels below belong to Q. We already have at least 131 edges
by [Small](../H36/Small.md) and the earlier floor of 130. Suppose Q has
131 edges, so its excess over degree eight is 22. By
[Thirteen30](Thirteen30.md) its degrees lie in 8 through 12. Call an
eight light, a vertex of degree at least nine heavy and one of degree
at least ten large.

## Paths, links and closed starts

The [path omission proof](../H36/Drop11.md) explicitly covers order 30
and excess 22. Its rank and local arguments concern one critical graph.
A failed two-edge path prescription in a link, even in an induced
restriction omitting the root, can omit at most two vertices including
the root. If the omitted pair is adjacent both are light. The order-19
pivot needed there also follows from the maximum degree twelve here.
At most 3·11−4=29 incidences lead from the three prescribed vertices
to the other sixteen in a minimal failure. If all sixteen were eights,
the light-star tests would require at least 32 incidences. Hence there
is a pivot of degree at least nine, as required in
[PathRank](../../simultaneous_selection/round5/PathRank.md).
Thus only up to ten omissions need testing. The checker reuses
`Drop11.path_test`, which covers these cases and one extra case at
order 31. No eleven-set estimate is needed here.

Use exactly the seed and path filters of [Nine](../H36/Nine.md).
For each forced path in a light or nine link, all light neighbours
off the path must disappear too. At most one is possible and only at
a light root. When there is such a neighbour every off-path neighbour
seeing it must be large, having lost two neighbours. This justifies
the generator `Nine.links` unchanged. It uses only the Round 3 seeds
and the preceding omission rule.

At a centre x with link F and a start v in F prescribe blue on the
edges among the neighbours of v outside F and x, denoting this set by
Xᵥ. The [closed-star proof](../H36/Star.md) applies. Success in Q−v
would allow restoration of v. Take a minimal induced failure retaining
Xᵥ. All retained unprescribed vertices have strong links, in particular
degree at least eight. A closed start forces out x and all F, so
the common remainder R outside x and F fails that prescription. By the
imported Round 11 prescription lemma at the comparison revision,
R needs at least 65 edges. Indeed it is colourable without constraints
and Xᵥ is triangle-free with at most 12−1−2=9 positions. At least four
positions must remain prescribed even after further deletions
preserving failure. On at most three vertices the only obstruction
beyond colour interchange could be a two-edge path, excluded by the
omission bound.

At a nine centre test the hypothesis that all its large neighbours
are tens. Under this hypothesis `Nine.complete` supplies closed starts
and their widths |Xᵥ| by the same degree, cut and diamond tests.
If p starts are supplied, p positive, R has 20 vertices and

    m = 131 − 72 + e(F) − Σ over F of (d−8)

edges. Apply the [simultaneous deletion argument](../H36/Nine.md)
with these sizes. Delete vertices of current R-degree at most three
until none remain, preserving each failure by the bipartition argument.
If q are deleted and L edges lost, q ≤ 2L ≤ 6q since R had no isolates
by copying the spokes of x. We require m−L ≥ 65. The deleted vertices
had sum of original R-degrees at most min(2L,L+⌊q²/3⌋). One of degree
i had at least 8−i neighbours in F, hence at least p−1−i starts. Thus
the total surviving prescription size is at most

    h = Σ |Xᵥ| − (p−1)q + min(2L,L+⌊q²/3⌋).

At least g = max(0,⌈(8(20−q)−2(m−L))/4⌉) remaining positions have
degree four through seven. For each single start, unprescribed ones
can be deleted together by restoration. Deleting i such vertices
costs at least max(2i,4i−⌊i²/3⌋) edges. Write b for the largest
i ≤ 20−q fitting the budget m−L−65. We require h ≥ max(4p,p(g−b)).
If no q,L works, this nine needs a neighbour of degree at least eleven.
No degree bound on the neighbours of other centres is inferred.

## Large centres

Two restrictions on large centres will suffice.

* No large centre x has only light neighbours. Otherwise the link F
  is connected by [Thirteen30](Thirteen30.md), so every start is
  closed by propagation along light edges. Every position has
  codegree three, since the only light-to-large label with no
  common heavy neighbour in the checked seed list is (3,0).
  Thus the remainder has 131−8d+3d/2 edges at centre degree d.
  For d ≥ 11 this is below 65. For d = 10 it is 66 edges on 19
  vertices, and every prescription has exactly four positions.
  A remainder vertex of degree at most three touches a start by
  minimum degree eight in Q. Removing it preserves failure and
  leaves at most three prescribed positions for that start, impossible.
  One of degree four through seven misses some start by the degree
  ceiling twelve. Removing it for this start leaves at most 62 edges.
  Minimum degree eight in R would require 76 edges, a contradiction.
* If d = 10 and the q heavy positions are all nines with q ≤ 3,
  no nine position has codegree five. Otherwise start at it. At least
  three light neighbours disappear along with it, forcing out x.
  All other lights disappear and the remaining nines disappear by
  connectivity since each has already lost x. The start is closed
  but has width 9−1−5=3, impossible.

## Signed prices

[Floor30.py](Floor30.py) starts a vertex of degree d at A−B(d−8).
On a light-heavy edge record the codegree p and the number j of heavy
common neighbours. For a large opposite endpoint pay U at (p,j) to the
light and subtract at the large endpoint. For an opposite nine use
V at (p,j,k), where k counts large common neighbours. The label lists
are L and N of [Nine.py](../H36/Nine.py). All small-root labels are
checked by indexing the corresponding list. The following additional
payments have nonnegative total.

* At a nine failing the tens hypothesis above, subtract D. At degree
  eleven or twelve add D per nine neighbour. This covers all deductions.
* At a light or nine vertex subtract G or J respectively per ordered
  adjacent pair of large neighbours. At a large vertex add G per
  light-large edge and J per nine-large edge in its link. Each
  triangle with two large positions balances exactly.
* At a nine subtract H per light-large edge in its link. At a large
  vertex add H per light-nine edge in its link. These triangles
  balance too.

At a large centre try every multiset of l light labels, with q=d−l>0.
For each require j ≤ q and p−j < l. The sum a of p−j is twice the
light-light edge count in the link, so is even and ≤ 2⌊l²/4⌋. The
sum b of j counts light-heavy edges. All link degrees are at least
two and at most d−4. A nine position also has link degree at most
five by the reverse codegree bound. Split the heavy positions into
s nines and t large positions, and let c count light-nine edges.
Consequently

    2q−q(q−1) ≤ b ≤ (d−4)q,
    2s−s(q−1) ≤ c ≤ min(5,l)s,
    2t−t(q−1) ≤ b−c ≤ min(d−4,l)t.

The second large-centre restriction gives b ≤ 4q in its case.
At most min(ts,5s−c) nine-large edges remain for the J payment.
The script checks each such upper bound, omitting the nine test
when its score is already negative before deduction.

| Degree | Scores checked | Maximum |
|---:|---:|---:|
| 8 | 5,172 | −83 |
| 9 | 72,515 | −76 |
| 10 | 51,149 | −82 |
| 11 | 116,266 | −87 |
| 12 | 244,107 | −7,939,504 |

Every local score is strictly negative, yet their sum must be at
least 30A−22B = 5,000. This proves the floor without assuming any
relationship between a witness's edges and the other marked edges.
Run `python3 -B Floor30.py /absolute/path/to/seeds` from this directory.
The calculation uses only integers, the Python standard library and
the cited repository inputs. It is outside Lean.
