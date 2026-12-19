# Removing the marked high–high edges at active order 32

Assume an original noncolourable 33-high host with 32 active vertices.
Write I = {u,v} for the inactive lows. By [Pages](../transition/Pages.md)
the original induced and critical excesses are both 18, the active
shortfall is 22 or 23 and the number m of marked crossings is four or
five. All edges marked inside A belong to the critical union.

**Reduction.** There is another such host with no larger m or active
shortfall in which uv is marked. All marked edges on the exterior are uv
and the two spokes of each common high neighbour of u,v. In particular
there are no marked high–high edges. Any high that has a marked crossing
is a common neighbour, except possibly a single high carrying all five
crossings to a five-cycle in A.

The new host admits high-only completion and satisfies the normalization
conditions of [Two](../transition/Two.md). Apply any further
original-host tests to this host with its own m, D and degrees. Neither
these data nor its marked graph need agree with either completed
successor in the transport tables.

## Choice of host

Among such obstructions with no larger D choose one minimizing m.
Normalize by Two and complete among highs. None of these moves can
increase m or D. By Pages, D is 22 or 23 and uv must now be marked.

A partial signing is legal when every triangle touched has both signs.
Delete the negatives, retain positives as bare and discard newly
orphaned unsigned edges. Every old triangle either persists or has a
surviving bare edge. No safe fourteen-set can appear. We never sign
within A. The critical union persists because its own triangles are
untouched, and deleting marked edges creates no critical witness.
Every active therefore remains low. Our signings never give a positive
edge to I, so the high count stays 33. The active bare degrees cannot
decrease. Thus **signing even one crossing is impossible** by minimality.

## Signing the exterior

Use the high signing of Two. Label each high by its set of marked
neighbours in I, using U, V, P for {u}, {v}, {u,v}, respectively.
Call a high with empty label outside. Among the labelled highs there
is no edge between two P vertices by the four-clique exclusion.
Freeze uv and every P spoke to I. Give every other marked high-to-I
spoke minus. On a marked chord between two labelled highs give plus
if their labels intersect and minus otherwise. All exterior triangles
already present are frozen or see both signs. Indeed a high triangle
must meet both U and V since each inactive neighbourhood is triangle-free.

Insert outside highs one by one, giving signs to the marked edges to
earlier highs. There are at most seven such edges at each step. Use
the single-colouring extension in Two. All earlier high–high chords
are signed. We can choose the first outside high specially.

Suppose this first high has a crossing, hence at most six earlier
marked neighbours. Their induced graph is triangle-free. The following
extra choices are possible on the new spokes, with U and V exchangeable.

1. With at most five earlier positions one can prescribe minus at any
   U or P position.
2. At two nonadjacent positions of types (U or P, V) one can avoid
   the ordered signs (+,−).
3. At two nonadjacent positions of types (P, U or P) one can prescribe
   equality of the signs.

The function `fans` of [Boards.py](Boards.py) proves these finite facts.
Pad by isolates to five or six. Put the distinguished positions first
and sort the other labels. Try every edge subset avoiding P–P edges,
an edge between the distinguished positions and triangles. When adding
an edge, remove exactly the words giving both ends the chord's sign.
Every list remains nonempty. The three tests visit 7,665, 75,843 and
57,858 labelled graphs.

## At most one crossing to I

Represent crossings by cells (exterior row, active column). Conflicts
mean the two crossings belong to a common triangle. This graph is
triangle-free by [CrossCoverage](../../../order67_lower33/CrossCoverage.md).
If it is bipartite, give opposite signs across each conflict, orienting
to give the possible I crossing minus. This signs the crossings alone.

Otherwise m=5 and the conflict graph is a five-cycle in a single row
or column by [SmallCut](../transition/SmallCut.md). In a single row
the high carrying all five crossings sees their five-cycle in A.
Use the exterior signing alone. No mixed triangle touches any signed
edge, giving the exceptional outcome in the statement.

In a single column with five high endpoints the exterior signing colours
every chord. Give the two ends of one chord the opposite sign to that
chord and alternate signs along the other four, signing all crossings.

In the remaining column case write the cycle as u, a, b, c, d in order.
Give the u crossing minus and the a and d crossings plus. To sign the
other two crossings, it suffices that the chord signs on ab, bc, cd
are not (+,−,+). If ab is negative use (+,−) on b,c. If cd is negative
use (−,+). Otherwise use (−,−) when bc is positive.

Each of a,d has type U or P. Each of b,c has type V or is outside,
since the cycle has no diagonal. If both have type V, bc is positive.
If both are outside, insert b first. It has at most five earlier
neighbours because of c and the crossing. Choice 1 gives ab negative.
If just b is outside, insert b first using choice 2 on a,c. The case
where just c is outside follows by reversing the path. Thus this
column also contradicts minimality.

## At least two crossings to I

The remaining small test uses the same signs on the exterior. The
two steps `boards` and `verify` of Boards.py work as follows.

* Take all four- or five-cell boards with the first two rows reserved
  for I, putting the larger of these rows first. Use every other row
  at least once. List cells in row order. Number active columns by
  first occurrence, ordering each row's old columns increasingly
  before its new ones. This gives one of the generated partitions.
* Choose any edges between active columns in a common row, any edges
  between high rows in a common column and all labels of high rows.
  Include uv. These are all adjacencies needed for conflicts and signs.
  Skip a four-clique on the specified edges or a crossing in no triangle.
* First try all nonempty signings of crossings alone, permitting zero
  for frozen and forbidding plus at I. On a conflict the two values
  must be opposite or both zero.
* When every high row used is P, sign the exterior as above, freezing
  all crossings. All mixed triangles are frozen since P vertices are
  nonadjacent and all spokes from P to I are frozen.
* Otherwise take the prescribed exterior signs, trying both possibilities
  for every unspecified high chord. For **each** such word independently
  seek a nonempty signing of high crossings, leaving I crossings frozen.
  Each conflict and its chord must have both signs or three zeros.
  The chord in A always has value zero. On the remaining boards choose
  an outside high to insert first and use choice 3. The checker finds
  a pair of nonadjacent earlier positions in its column for which
  restricting the two chord signs to equality suffices for every word.

Here are the disjoint case counts. They count labelled tests.
Only the common-page outcome need be retained.

| m | Direct crossing signing | All high rows P | Arbitrary remaining signs | Choice 3 |
|---:|---:|---:|---:|---:|
|4|85|56|57|0|
|5|1,934|554|1,057|18|

This completes the reduction. In the retained hosts each marked high
has at least two marked low neighbours, so the high normalization
restrictions hold. Completing among highs changes no marked edges.
Run `python3 -B Boards.py` with assertions enabled.
