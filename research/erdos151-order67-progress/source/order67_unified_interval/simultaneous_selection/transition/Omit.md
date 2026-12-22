# No reduced noncolourable host with 33 highs

Under the inputs of [Complete](Complete.md), **a reduced noncolourable
obstruction cannot have 33 highs**. This uses the absence of nonempty
signings and the completed diameter. An **original** 33-high obstruction
would therefore require at least one promotion and a≤33. The original
endpoint remains open.

## Omitting edges after a deletion

Suppose an inherited marked restriction with M edges and T triangles
admits a good edge colouring. A triangle has one minority edge, the
unique edge of its colour. At least M−T edges are never minority. On
these edges join two if they occur together in a triangle. The conflict
graph is triangle-free. Three pairwise incident graph edges form either
a triangle (which has a minority edge) or a star. In the latter case
the three required chords give a K₄.

For L=max(0,M−T) one may thus omit at least

    f(L) = [L≥1]+[L≥3]+[L≥6]+[L≥9]

edges simultaneously. These are elementary triangle-free independence
bounds. At six vertices, either a vertex has three independent neighbours
or it has three nonneighbours containing a nonadjacent pair. At nine
vertices absence of an independent four forces all degrees at most three
and at least three by the six-vertex bound on the nonneighbours. This
contradicts parity.

Take an independent family in the conflict graph. Omit each of its edges
from the comparison of its own colour. Every triangle in the restriction
still has both colours represented, since only majority edges were eligible
and at most one per triangle was omitted. Thus both comparisons, each
also containing all inherited bare edges, are triangle-free and have
independent sets safe in the restriction. This gains **2f(L)** in the
width floor. The colourings and omissions may depend on the restriction.

## Surplus bound for the remaining witness

Here a=34, E=e=18 and all highs are pure by Complete. Every witness
spans A by Restart and has excess at least 18 by the strict mixed
inequality. Thus all marked edges form a single minimal witness Q.
Let M,T now denote its edge and triangle counts, δ=T−M and j the
degree of a vertex in Q. By [Strict25](Strict25.md) and [No14](No14.md),

    δ≥1,       Σ s = 1524·18−760·34−312δ = 1592−312δ.

All local slacks s are nonnegative, and j≤11 by Complete. Let t count
triangles through the vertex. We have t≥j+2 except possibly at nines
with t=10, each of which costs at least 318 slack.

* At eight this is the ten-edge link bound. At nine the only link
  below eleven edges in the TenPrice catalogue has eight positions of
  degree two and one of degree four. The former have mixed prices at
  most 77 each, the latter at most 194 by the forbidden labels in
  [No13](No13.md). A heavy position costs zero. Thus
  s≥2168−104·10−8·77−194=318.
* At j=10,11 all positions have degree at least two. At link degree
  d the price is at most 77+133(d−2) by the mixed price table.
  For t≤j+1 this gives s≥488+1680(j−8)−104(j+1)−77j−266>1280.

Hence δ plus the number of exceptions is at most five.

## One deletion per high root

For a high x let r be its number of active neighbours. If r>0, deleting
its closed neighbourhood leaves a good colouring. These r neighbours
are independent, so losses of edges and of triangles in Q add exactly.
With M' and T' the residual counts,

    M'−T' = −δ + Σ_{y in A adjacent to x}(t_y−j_y) ≥ 2r−5.

The comparisons after this deletion have independence number at most
twelve since a safe set there extends by x. Improve the root floor of
[Order24](Order24.md) by 2f(max(0,2r−5)), both in the grouped high
inequalities and independently in the all-high sum. At r=0 retain the
previous floor. The gain is never added twice to the same inequality.

Add two inequalities from [Families](../../pure_neighbourhoods/Families.md).
At b=10,11,12,13 and t high neighbours put
F=(50+[t>6],36+[t>6],25,13) and Z=(17,8,3,0), respectively.
For each neighbour y write r_y=b_y−t_y, its bare degree into A.
The sum of r_y over the neighbourhood is at least 2(34−r)−F.
The sum of r_y+min(r_y,14−b) is at least 2(34−r)−2Z by the private
and zero allowances. These rows are grouped by the root's (b,t).

## Exact replay and scope

Run `python3 -B Omit.py` after the checks through Bridge, including
No13. It rebuilds the small links, then uses Complete.exact with m=0,
fixing the width row at each of the three possible W. The corrected
upper numerators of the eight D cuts per width have these maxima
at scale 10⁸.

| W | Maximum |
|---:|---:|
| 1370 | −445485325547 |
| 1366 | −1748701558715 |
| 1362 | −4009931641351 |

This discharges the reduced endpoint even without the last D refinement
from integration. Any original with a=34 has no inactive low to promote
and so would lead to this endpoint. This removes the last 14 such
original triples. All other surviving routes in Bridge already have
H≥34 on the chosen side. On the reversed side H=33 also required a=34,
so these routes are unaffected by deleting the six final states.

The updated tables [Original2.csv](Original2.csv), [States2.csv](States2.csv)
and [Routes2.csv](Routes2.csv) give 165 original triples, 255 reduced
states and 782 records. There are 58, 52, 34 and 21 original triples
at e₀=16,18,20,22 respectively. The colourable case is separate.
