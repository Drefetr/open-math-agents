# Common neighbours of the inactive pair

Continue [Two](Two.md) at original H=33, a=32 and E=e=18.
All conclusions about reductions to other hosts are joined only on
the invariants stated in the relevant step.

## No zero-crossing host

Only a four-page book with 18≤D≤20 remained after the additional
signing of Two. The marked link of either inactive endpoint is an
already maximal triangle-free four-leaf star, so the completed link
independence number k in its column is four. No vertex has a bare edge
to one endpoint and another edge to the other, since uv is marked.

Use the auxiliary graph in which the four high pages lose their
spokes and uv becomes bare. The width is at most 1372+2−16=1358.
Each endpoint now has degree six and weight twelve, with the other
endpoint among its neighbours. Sum the two root rows of Two at these
two vertices as well as retaining the earlier 33-root tests. For each
endpoint put
`1358−24−floor` on the left. The floor is 4T₁₂(60) when r>0 and
min(4T₁₂(60),18+4T₁₂(59)) otherwise. On the right count twice the new
weight of each old bare neighbour, once per incidence. This is 2(d+b)
on A and 4b at the old highs. The number of these incidences is
l=b−t−r at each such vertex. The price in [Pages.json](Pages.json)
gives corrected numerator −342588306513 at each of the three cuts.
Thus m=0 is impossible throughout the original a=32 range, including
after normalization preserving the triple.

## Positive crossings and a marked uv

Here only threshold zero remains from Two. Again l≤1 and ls=0.
Let K be the number of common neighbours of u,v. All corresponding
edges are marked. Thus 1≤K≤12 and the vertices with s=2 count K
exactly, including those in A. Restore an intermediate s=1 column
on A by averaging s=0 and s=2 before counting them. The unchanged
rows are affine in s.

At each endpoint the common neighbours form an independent set even
in the completed link since they all see the opposite endpoint.
Therefore K≤k. If k=h−1, every edge in the completed link meets
one centre. As the original link had no isolates, it was itself a
star. In this case K is either one or k. For each range lo≤K≤hi,
the checker uses these implications and also sums the two k bounds.

Strengthen the uses row of Two. A high with s=1 and h=j+1 needs a
triangle on its unique inactive spoke, so it uses at least one marked
edge from an active vertex to that inactive low. Charge that particular
active-to-high edge against the same four available slots as in Two.
The two classes of charged highs are disjoint.

Use [PairPrices.json](PairPrices.json) at U=1366 for D≥23.
Each key gives U,lo,hi. Take the best valid price separately at each
K. This rules out D=24,25 entirely since the unmarked uv case already
failed there. At D=23, uv is marked and K can only be four or five
in the normalized host.

## At least four original crossings

It suffices now to consider 20≤D≤23. Suppose a host has m≤3.
Among such hosts of order a=32 and induced excess 18 with no larger
D, take one minimizing m. By the book test m is two or three.
Its crossing conflict graph is triangle-free by CrossCoverage, hence
bipartite. If at most one crossing meets I, orient the bipartition so
that crossing is negative. The two crossings of every mixed triangle
then have opposite signs. Delete the negative edges, keep the positive
ones bare and discard newly orphaned chords. No edge internal to A can
be orphaned since E=e and J is the critical witness. No original high
is lost, and each active vertex has at least eight marked neighbours
left, so no active vertex becomes high. This gives m=0 without increasing
D. Therefore at least two crossings meet I.

There is at most one marked crossing zy to a high y, with z active.
If there is one, its triangles must use another crossing to I at z.
Apply the high signing in the zero-crossing proof of Two, treating
only high and inactive edges in the first instance. Freeze the common
pages of a marked uv as there. If y is not such a page, sign zy
positive. All its triangles then have a negative spoke from y to I.
No other triangle involving A meets the signing. This reduces m and
does not increase D, contradicting minimality. If y is a page, keep zy
frozen. Exactly one of u,v meets z, since both would give a K₄.
Then the triangle at zy is untouched. This proves that after the
signing and high-only completion all high vertices are pure or common
pages, with at most one special page y of marked degree three. All
crossings are preserved in the frozen case. No marked crossing was
created. These hosts already meet the Normal conditions used in Two.

Write ep=1 for a special page and ep=0 otherwise. Use the original
33-high rows for this new host with 2≤m≤3, the same U=1372 from
Layer, and the triple of Two. Every high has exterior marked degree
zero or two. The starter needs no deduction. In addition apply the
following separate comparison.

* If uv is unmarked the exterior has no marked high edges. Keep the
  graph unchanged.
* If uv is marked make uv bare. Delete the spokes of all ordinary
  high pages. At a special page y retain zy and the spoke to the
  endpoint meeting z, deleting just the other spoke. At a common
  active neighbour w of u and v, discard each of wu,wv that occurs
  only in the triangle wuv. At least one can be discarded. Without
  a special page, a further triangle on each would require two more
  distinct crossings in addition to wu,wv. With a special page there
  is no common active neighbour, since it would have to be z. Every
  destroyed triangle contains uv and every other triangle survives.

In either comparison host the active marked graph persists, and the
active bare degrees are unchanged. Apply the two summed rows from
[Layer](Layer.md) with critical excess lower bound 18. They require
neither diameter completion nor H=33 on this auxiliary graph.
The active bare neighbour count r stays fixed at every vertex.
For each old vertex take the larger coefficient separately in each
row over the following options for (bare, marked, marked into A).

* An active vertex has (b,h',j) with j≤h'≤h.
* An ordinary high has (b,0,0), and the special page has (b,2,1).
* An inactive endpoint has (b+adj,t+n,t) with 0≤t≤j and 0≤n≤ep.

Omit options of total degree over thirteen. The existing interpolation
towards I is valid here. For fixed old vertex data the new coefficients
are independent of s. At highs the remaining exterior spokes have
s fixed, and at inactive lows s=adj. An active column with both a bare
and a marked contact into I is impossible for marked uv. At an active
vertex the bound h−j≤2+ep follows directly from the possible endpoints.

[SmallPair.json](SmallPair.json) supplies three integer prices for
(adj,ep)=(0,0),(1,0),(1,1). Every relevant numerator in
[SmallPair.csv](SmallPair.csv) is negative. This contradicts the
choice of a minimum m, hence every surviving original host here has
m₀≥4. In particular D₀≥22.

## Replay and joint table

Run `python3 -B Pages.py` after Two. The checker uses only integer
arithmetic for the prices, including family rounding allowances.
[Pages.csv](Pages.csv) refines each open alternative of Two before
the separate SmallPair check. For D=20,21 that check and the book
check exhaust all possibilities by m≤D−18. The final classification
and inherited original IDs are in [Original5.csv](Original5.csv).
[Routes5.csv](Routes5.csv) restricts parent masks and the separate
m₀ projection, retaining outer ranges on all other fields. It does
not assert joint realizability of the projected entries.
[States5.csv](States5.csv) counts 187 states on the minimum-positive
side and 540 detailed records. There are 119 original triples.
The only survivors at a=32 have the following necessary conditions.

| D₀ | m₀ | H after minimum signing and completion | X₀ lower bound |
|---:|---|---|---:|
| 22 | 4 | 35 | 50 |
| 23 | 4 or 5 | 34 or 35 | 51 |

Both rows require E=e₀=18. At D₀=22 the four crossings use all active
degree slack. At D₀=23 the normalized inactive pair has four or five
common neighbours. The number of common neighbours refers to the
normalized 33-high host alone.
