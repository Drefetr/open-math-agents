# Exterior marked support through ten crossings

Assume the noncolourable obstruction after all signings, before or after
diameter completion. Write O for the complement of A, m for the marked
cut size, and r for the number of inactive lows. Require r≤10. This holds
at H≥33 with a≥24. Use the degree cap thirteen and the critical minimum
eight. The following table strengthens [Cut.md](Cut.md). All edges and
degrees in the proof below are marked unless otherwise indicated.

| m | Possible crossing degrees of the exterior vertices of positive marked degree | Edges within O |
|---|---|---|
| 0 | None | None |
| 1–4 | Impossible | |
| 5–8 | m | None |
| 9 | 9 or 5,4 | None for one vertex, their edge for two |
| 10 | 10 or 6,4 or 5,5 | None for one vertex, required for 6,4, optional for 5,5 |

Each active vertex has at most five crossings. At most ten vertices in O
have marked degree at least eight, since they are inactive lows. The graph
on O has a good colouring since every minimal obstruction lies in A.
A good colouring avoids monochromatic triangles. A signing may leave
edges unsigned but each triangle that it touches must have both signs.
Only the empty signing remains, by assumption.

## Three exterior colouring choices

These use the [order-17 path input](../../critical_transfer/Path17.md),
including the head construction there. Whenever the pivot has at most
eight nonneighbours, we can colour all its spokes red, its neighbourhood
blue and all edges from any one specified nonneighbour into the
neighbourhood red, by leaving that vertex headless.

* **Path.** Either colour can be prescribed on both edges of an induced
  path of length two in O. In a smallest failing induced subgraph containing
  the path, every other vertex has degree at least eight by the degree-seven
  spoke extension. Thus its order is at most thirteen. Apply Path17.
* **Square.** All four edges of any induced four-cycle in O may be made
  red. In a smallest failure the t other vertices again have degree at
  least eight, so t≤10. If any cycle vertex sees at least t−7 of them, use
  this pivot and leave the opposite position headless. Otherwise t≥8
  and the K₄-free edge bound gives
  8t ≤ 2⌊t²/3⌋ + 4(t−8), impossible for t=8,9,10.
* **Flip.** For any edge xy of O there is a good colouring in which
  each common neighbour has opposite colours on its two spokes to x
  and y. Thus one may leave xy unsigned. In a smallest failing induced
  subgraph containing xy, any vertex besides x,y which is not a common
  neighbour has degree at least eight by the same extension. There are
  at most ten such vertices. If either endpoint has at most eight
  nonneighbours, the head construction with that pivot works. Otherwise
  each sees at most one of those ten vertices.

  A common neighbour z of degree at most seven could now be restored.
  Its link includes xy. In the remaining at most five link positions
  x and y have at most one neighbour each, necessarily distinct when
  both exist by K₄-freeness. If those positions induce a bipartite
  graph, take a bipartition, place x,y oppositely and orient them so at
  most one further edge is uncut. Otherwise the remaining link is a
  five-cycle. It admits a cut with one uncut edge placing any specified
  pair of positions oppositely, by choosing the uncut edge. Use this
  for the two attachments, so every edge at x and y is cut. In both
  cases colour the two classes of spokes from z oppositely, choosing
  the orientation to avoid a monochromatic triangle on the sole uncut
  edge if present. This preserves the flip property.

  Hence all vertices besides x,y have degree at least eight, at most
  ten in total. If there is no common neighbour the condition is empty.
  Otherwise there are at most nine noncommon vertices. Since both
  endpoints miss at least nine, both see only common vertices besides
  each other. These are independent. Colour the two stars uniformly
  oppositely off xy and keep any good colouring of the remainder.
  This proves the flip claim.

## Crossing positions

Represent each marked crossing by its row x in O and column a in A.
Two positions are linked by L when they are in the same row and the
two columns are adjacent. They are linked by Y when in the same column
and the two rows are adjacent. Thus an L link requires opposite signs
on its two positions when edges in A are left unsigned. A Y link only
forbids the pair in which both signs equal the colour of the joining
edge of O. These are all constraints once a good colouring of O is fixed.

The graph L∪Y is triangle-free by K₄-freeness. Every component is
nonbipartite, or else signing its positions alone by the bipartition
works. In particular each component has at least five positions. A
component of size five is a five-cycle in one row or column by the
[crossing argument](../../integration/Proof.md).

Call a row pinned when L in that row is nonbipartite. Such a row
contains at least five positions.

## No pinned row

We claim m=0. Otherwise, sign all of O and all crossing positions.
If there are two components, each has size five and must be a column
cycle. Each can be signed for any exterior colouring by alternating
around the cycle with one equality, opposite to its joining edge.
So consider a single connected component.

Repeatedly remove a whole row incident to at most one Y link, counting
multiplicity, keeping the induced graph on the other positions. We
can always extend back, choosing the row bipartition and reversing if
necessary. Connectivity of the remaining position graph is preserved
since such a row cannot connect two other rows. If the graph has at
most as many edges as positions, use a bipartition or alternate with
one equality on a Y edge of the unique odd cycle and colour attached
trees alternately. An odd cycle must have a Y edge because each L row
is bipartite. If the number of Y links is at most the number of rows,
the connected graph of rows is a cycle, possibly two parallel links.
Choose a bipartition on each row and its global orientation so that
each row handles the one outgoing Y link around this cycle by giving
its position the opposite sign to the joining edge. We may therefore
assume that both edge counts strictly exceed the indicated limits.

If L is empty, independently at each active column the at most five
positions have a triangle-free Y graph. Use a bipartition or the
five-cycle rule. If there are two columns meeting in just one row,
only the signs at this shared row might need to be opposite. A
bipartite column permits either sign there. If both are five-cycles,
choose two consecutive edges in one column meeting away from the
shared row and use the Path choice in O to give them equal colours.
This column now permits either sign at the shared row. Indeed alternating
with the sole equality on either of these edges gives opposite options
at the shared row.

The remaining finite test in SmallCut.py covers connected incidence
boards of size at most ten. Each row is a bit mask of active columns.

1. Add single incidences, allowing a new endpoint on either side.
   This covers every connected board by a spanning tree followed by
   its remaining edges. Sorting by degrees and trying every permutation
   within ties on the smaller side, then sorting rows on the other,
   identifies only isomorphic boards. Each column size t is at most
   five and gives at most ⌊t²/4⌋ Y links.
2. Consider row pairs meeting in at least one column. Enumerate their
   possible joining edges. A triangle of row pairs with a common column
   is forbidden. To save work, decide all pairs with intersection size
   at least two, then complete the other pairs maximally subject to
   these triangle restrictions. Equivalently start with each chosen
   set of omissions among the multiple intersections, omit one edge
   per as yet uncovered triangle, and retain minimal omissions among
   the single intersections. For every actual graph we can follow this
   process omitting only absent pairs. Any added singleton-intersection
   edges are fictitious extra constraints with freely chosen colours.
3. A pair of columns cannot be adjacent if they are shared by two
   joined rows, by K₄-freeness. This test is unaffected by the fictitious
   edges. Enumerate every row bipartition up to individual reversal
   and include all remaining column pairs cut at every common row.
   The actual L is contained in one of these systems by taking its
   row bipartitions. Adding these constraints is safe. Both earlier
   edge-count lower bounds still apply.
4. For each of these enlarged systems test all assignments satisfying
   L. An integer bit set holds the colourings of the joining edges
   failing every assignment by the Y rule. It is empty, or every failure
   requires unequal colours on a pair of incident joining edges in one
   column. These form an induced path if both edges are real, since a
   triangle in a single column is impossible. Apply the Path choice
   or set the fictitious colour freely to obtain equality.

Thus a suitable good colouring of O extends to a nonempty signing, a
contradiction. At m=0 the good colouring alone signs O, so O is edgeless.

## A pinned row

Leave all crossing positions in one pinned row x unsigned. There are
at most five other positions. If none remain, a good colouring signs
O, so it is edgeless. Otherwise seek to sign O and every remaining
position. Now a Y link to the frozen row x forces the free position
to have sign opposite to the joining edge.

First suppose some other row y has a nonbipartite L graph after adding
the column x when xy is present. Then y has at least four old positions,
at least five if xy is absent. Freeze all its crossings too and freeze
xy if present. Use the Flip choice at xy, or any good colouring of O
if absent. There is at most one other crossing za. It can be signed
since at most one of x and y can force it. Indeed if it exists then xy
is present, and simultaneous forcing would create a K₄ on x,y,z,a.
Thus O has no edges except possibly xy, and there are no other
crossings, by absence of signings. Counting the two rows gives the table.

Otherwise, the remaining L rows are bipartite even after adding column
x where applicable. A remaining row with no Y link may be signed alone.
If x participates in no Y link the free case applies to the remaining
positions. In the other cases use the second test of SmallCut.py.

1. Generate all boards with one through five free positions, now also
   allowing a new row and column simultaneously. Add x as row zero,
   recording any nonempty subset of the displayed columns. Only its
   contacts in these columns matter.
2. Test all joining edges and all L constraints on free positions
   respecting the same K₄ restrictions. Skip a configuration when no
   row bipartition would permit all positions forced by a single
   joining edge xy to be given the same sign. Such a configuration is
   precisely the nonbipartite extension case already treated.
3. Apply the previous bit-set check with the extra forced signs. Also
   discard monochromatic exterior triangles. For every nonempty
   failure set, the checker finds one of the following ways to avoid
   it. Use Path as above, use Flip on the third edge of a triangle
   to make the other two colours opposite, or colour all edges of a
   square red. In the last case every consecutive pair in the square
   shares an active column, so both diagonals are absent.

These signings are nonempty and impossible. The table follows.

## Replay and consequences

Run `python3 -B SmallCut.py` with assertions enabled after the Path17
input. At ten free positions the 1,239 boards give 6,835 systems
admitting every joining colouring and 37 more handled by Path. At
five positions outside a pinned row there are 34 initial boards.
The 10,492 tested systems are split into 9,997 by unrestricted
extension, 475 by Path, 18 by Square and two by Flip.

After diameter completion every inactive low has positive marked degree.
Thus r≥2 requires m≥9 and r≥3 requires m≥11. If r=2 and m≤10, the
two inactive lows have total degree slack at least 14−m since their
bare degrees are at most five and the marked degrees sum to at most
m+2. If r=1 and m≤10, its degree slack is at least max(0,8−m).
The lower bounds on m also apply to the predecessor's marked cut,
since this cut cannot grow during signing or completion.
