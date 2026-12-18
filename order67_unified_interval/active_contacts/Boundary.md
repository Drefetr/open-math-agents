# Small marked cuts by simultaneous signing

Use the reduced marked graph, with no nonempty partial signing as in
[Rank.md](Rank.md). Write r for the number of positive marked degrees
outside A, and L for the number of inactive lows. Every inactive low
has positive marked degree. Write c for the number of marked edges
between A and its complement O, and X₁,Y for AAO,AOO triangle counts.

* If r ≥ 2 then c ≥ 8.
* At c = 8 with r ≥ 2 the nonzero crossing degrees on A are 4,1,1,1,1
  and on O are 5,1,1,1. Also X₁ = 5 and Y = 4. The outside centre of
  crossing degree five has marked degree at least eleven.
* If r ≥ 2 and L ≤ 8 then c ≥ 9.
* If r ≥ 3 and L ≤ 6 then c ≥ 10.

The first two results hold even for a cut with the inside enlarged
arbitrarily from A. In those results r always counts the remaining
positive outsiders, using their original marked degrees.

## Exterior signing

Consider c ≤ 9 and r ≥ 2. All marked edges meeting O together admit
a good colouring, since no minimal obstruction is contained there.
A component of positive outside vertices without crossings would give a
forbidden signing by restriction to it. More generally X₁ must be
positive, since otherwise the exterior colouring itself signs every
touched triangle. Also Y must be positive. Otherwise any OO edges alone
can be signed, and in their absence the positive outsiders supply at
least 5r crossings by minimum positive marked degree.

Make a conflict graph on crossings, joining pairs in a triangle. Each
component must be nonbipartite, since alternating signs on a bipartite
component would sign all touched triangles. A triangle in the conflict
graph would give a three-spoke star completed to a K₄. Thus each
component has at least five vertices and for c ≤ 9 the conflict graph
is connected. In particular the bipartite graph of crossings on their
endpoints is connected.

Two large stars can be discarded before enumeration.

* If an inside vertex meets at least c−1 crossings then there is exactly
  one crossing elsewhere, by X₁ > 0. It has no AOO neighbour and a single
  AAO neighbour. Colour the exterior well and set this extra crossing
  opposite that neighbour.
* If an outside vertex meets at least c−2 crossings, leave all its
  spokes unsigned. Colour OO well. One or two remaining crossings must
  supply all AOO contacts. A spoke meeting a central spoke in an AOO
  triangle must oppose that OO edge. If two remaining spokes share
  their outside end, the only additional constraint is to oppose each
  other if joined by an AAO triangle. In that case both cannot be forced,
  since the two inside ends and two outside ends would form a K₄.
  If their outside ends differ, the only additional constraint is a
  possible AOO triangle between them. Again both cannot be forced in
  that triangle by K₄-freeness. A free spoke can oppose the OO edge
  of this last triangle. These choices sign every touched triangle.

## Finite check

Run `python3 -B small_boundary.py` with assertions enabled. For sizes
5 through 8 the crossing degrees on either side are unrestricted.
At size 9 only, use the original A and its crossing degree bound five
from k ≥ 8 and d ≤ 13.

1. Generate connected zero-one tables of occupied crossing cells, adding
   one cell at a time sharing at least one old endpoint. Connectivity
   supplies such an order. Relabelling the rows and columns after each
   step only merges equivalent tables.
2. Choose the OO and AA edges separately among pairs labelling conflicts.
   Each selected edge creates all its conflicts simultaneously. Reject
   triangles within either type and occupied rectangles completed to a
   K₄. Reject bipartite conflict components, including isolates. This
   rejection also applies if all still-allowed edges together leave
   such a component, since deleting edges preserves bipartiteness.
3. Take any good OO colouring. Leave AA unsigned. On AAO conflicts
   crossings must oppose one another or both be unsigned. Take zero on
   odd components and test both alternating assignments independently on
   every bipartite component. In each AOO triangle the two spokes must
   supply a sign opposite the OO edge. Record precisely which OO label
   vectors this test fails to sign. If none fail we have a contradiction
   regardless of the OO colouring.
4. For the survivors let F be the set of outside crossing endpoints.
   Enumerate every completion of OO on F, keeping exactly the chosen
   conflict labels and rejecting K₄. The last flag in the output records
   whether **some** such completion has **no** good colouring with a
   successful label vector. A false flag gives a contradiction if every
   good colouring on F extends to OO.

There are 12, 32, 67, 181, 441 crossing tables respectively. The
following counts are labelled check cases, with possible repetitions.

| c | X₁ | Y | false | true |
|---|---|---|---:|---:|
| 8 | 5 | 4 | 36 | 0 |
| 9 | 5 | 5 | 768 | 0 |
| 9 | 5 | 6 | 120 | 0 |
| 9 | 6 | 4 | 1128 | 0 |
| 9 | 7 | 3 | 12 | 0 |
| 9 | 7 | 4 | 540 | 0 |
| 9 | 8 | 2 | 0 | 12 |

There are no smaller survivors. For c = 8 the script checks the stated
crossing degrees and counts. The four OO labels form a four-cycle and
every failing label vector alternates on it. Move the outside centre
into the inside. There are still at least three positive outsiders and
the new cut has size 8+h−10, where h is the marked degree of the
centre. Hence h ≥ 10. Equality would give an inside crossing degree
five at cut size eight, impossible. This proves the second claim.

## Extending OO colours

In a triangle-free link of order at most seven there is a cut with at
most one uncut edge. At order at most six any one specified edge can
also be required to cross the cut. Bipartite links are immediate.
The function `links` checks the rest by fixing an induced shortest odd
cycle of length five or seven, trying all other edges, retaining
triangle-free choices and testing all cuts up to complement. Thus when
restoring a vertex of current degree at most seven, colour the two
classes of spokes oppositely, putting the endpoints of the possible
uncut edge opposite its colour. The extra prescription at degree six
or less works even for an unsigned specified edge.

For c = 8, or c = 9 with r ≥ 3, every surviving table has |F| ≤ 5 and
some outside crossing degree g ≥ 5. Moving that endpoint inside gives
c+h−2g ≥ 8. Thus h ≥ 9, making it an inactive low. In OO repeatedly
remove vertices outside F of current degree at most seven. All remaining
vertices outside F must be inactive lows, so the remainder has order
n ≤ |F|+L−1. For c = 8 and L ≤ 8 this is at most eleven. For c = 9
and L ≤ 6 it is at most ten.

No adjacent pair outside F can remain. They would have at least 16−n
common neighbours forming an independent set. Each such neighbour has
degree at most 2n−16 < 8 and so belongs to F. For the two bounds just
given, 16−n is strictly larger than |F|. Thus the remaining vertices
outside F are independent and cannot have degree eight either. Restore
the removed vertices in reverse order. Every good colouring on F
extends, leaving only the true flag case.

## The last two endpoints

In the true case c = 9 and F = {y,z} with crossing degrees five and
four, respectively. The edge yz exists since Y > 0. The transfer
above gives h(y) ≥ 9. Moving z instead gives h(z) ≥ 7, with equality
impossible since it would give inside crossing degree three at cut
size eight. Both are inactive lows.

Sign all OO edges except yz, leaving all crossings unsigned. To find
the signs, keep y,z and their common OO neighbours W, and repeatedly
remove every other vertex of current OO degree at most seven. At most
L−2 ≤ 4 other vertices remain. Since W is independent, each of its
members now has degree at most six. Remove W. Colour the graph left
on at most six vertices well by the same small-link extension, then
erase the colour of yz. Restore W requiring yz across each cut, so
the two spokes oppose one another. Restore the earlier vertices
normally, since none saw both y and z. This signs every touched
triangle. The signing is nonempty because r ≥ 3 and only y,z have
crossings. This contradiction proves the final bound.
