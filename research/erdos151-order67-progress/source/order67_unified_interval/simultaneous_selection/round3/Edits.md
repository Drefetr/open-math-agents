# Minimum signs on the edges meeting A

Use the original host and the fixed changed set of
[BeforeCompletion](../transition/BeforeCompletion.md). As in
[Canonical](../transition/Canonical.md), minimise the number of positive
edits on this set, before any bare insertions. Write O for the exterior.
Write c for the **retained** marked crossing count and d = c₀ − c for
the number of changed crossings. Let i = (e₀ − e)/2 be the
number of edited AA edges. Write p and q for the positive edits of
these two types, respectively AA and crossing. Only p and q in the
minimum orientation are tested. The complementary counts i − p and
d − q need not satisfy the minimum tests.

Every mixed triangle uses two marked crossings. Join these two positions
in the conflict graph. Each position has a neighbour because it was marked.
The conflict graph is triangle-free. Three pairwise incident crossing
edges would share one endpoint, and the three required chords would give
a four-clique together with that endpoint. Every triangle meeting an
edit has both signs. In particular when c = 0 every mixed triangle has both signs.

## Positive retained cut and a shared negative

Suppose there is exactly one retained exterior marked vertex x. Every
retained crossing meets x. Suppose i = p = 2, with one negative crossing
and at most one positive crossing. Each of the two positive AA edits
must be uniquely positive in some triangle, since otherwise it could
be flipped to negative. No triangle meeting either edit lies inside
A, since it would lack a negative sign. Hence both witnesses use
the one negative crossing and a retained crossing, all at x.

If all edited crossings meet x too, reverse all AA and crossing signs.
There is no mixed triangle with an OO chord, and this reversal lowers
the number of positives. Otherwise just one positive crossing lies
outside the row of x. It has only one triangle. Indeed it has no second
crossing in its row, and only the crossing at x in its column could
supply a triangle. This triangle has a negative OO chord, as the
outside crossing must be uniquely positive somewhere and a retained
OO edge is impossible. Now reverse the two AA edits and the negative
crossing at x. All mixed triangles within the row of x preserve both
signs. The sole triangle at the outside crossing keeps both its positive
crossing and its negative chord. All other triangles are unaffected.
This saves one positive, again contradicting minimality.

## Direct tests at c = 0

From here on, every crossing is edited.

* If all i edited AA edges are positive, so p = i > 0,
  each must be the unique positive edit in some triangle. Otherwise
  flipping that one sign would be cheaper. This triangle cannot be
  internal and hence uses two negative crossings. Different AA chords
  require different pairs. Mantel on the d − q negative positions gives
  i ≤ ⌊(d − q)²/4⌋.
* If p = 0 < i, each edited AA chord still lies in a mixed triangle,
  since no triangle inside A can supply a positive sign. Therefore
  i ≤ ⌊d²/4⌋.
* A bipartite conflict graph permits opposite signs on the two parts,
  making a smaller part positive. This handles every mixed triangle
  regardless of the signs on its chord. Independently, retain or reverse
  *all* AA edits, keeping the cheaper choice. Every touched internal
  triangle still has both signs. All OO edges stay fixed. By minimality,
  p + q ≤ ⌊i/2⌋ + ⌊d/2⌋. This works in particular for d ≤ 4.
* At d = 8,9 the input has i = 0. Each positive crossing must be uniquely
  positive somewhere, hence adjacent to a negative crossing. With at
  most one negative, every positive would see the same negative. They
  would be independent by triangle-freeness and the bipartite test
  would contradict q ≥ d − 1. Therefore q ≤ d − 2.

## Larger conflict graphs

In the input, d = 5,6,7 has i ≤ 2. The following are upper bounds on
p + q, with no claim of attainment.

| d | i = 0 | i = 1 | i = 2 | Connected boards | Priced cases |
|---:|---:|---:|---:|---:|---:|
|5|3|3|4|12|5,030|
|6|3|3|5|31|30,344|
|7|4|4|6|65|230,856|

A crossing position is an incidence between a row in O and a column in
A. Each column has at most five positions by the critical minimum degree
eight and ambient degree cap thirteen. If this bipartite incidence graph
is disconnected, each component has at least two positions, since every
conflict lies inside one component. If any conflict component is
nonbipartite then it needs at least five positions. Thus only a split
of seven into five and two remains. The two positions can always be
signed oppositely, independently of the chord. Add one to the five-row
bound in the table, which fits the seven-row bound.

[Board.py](Board.py) uses the connected incidence generator of
[SmallCut](../transition/SmallCut.md). Adding a single position to a
connected board may introduce a new row or a new column. A spanning tree
followed by the remaining edges gives such an order for every connected
board. Sorting and permuting within ties identifies only isomorphic
boards. For each board the following test uses integer bit sets.

1. Enumerate all OO chords Y joining rows that meet in some active
   column. Exclude a triangle of rows sharing a column by four-clique
   freeness. Every such OO chord is edited by
   [SmallCut](../transition/SmallCut.md), since the retained marked
   exterior is empty. Keep its sign fixed. If Y is empty, reversing
   AA and crossing signs together preserves validity. This already gives
   p + q ≤ ⌊(i + d)/2⌋. Otherwise, bit j of `ok(k)` says the OO sign
   vector j works with crossing signs k. For each row pair, every
   common column prohibits assigning the chord and its two positions
   all the same sign. A single chord has just one sign across all columns.
2. Consider each potential AA chord ab whose columns occur in a common
   row. Disallow it if two such rows are joined in Y. A four-clique would
   result. Take the partition of each row according to the original
   minimum signing. Reversing a whole row preserves this partition, so
   one position can be fixed when enumerating partitions.
3. For every allowed pair ab whose positions in some row are separated by
   this partition, require them to stay opposite there. This extra
   condition works even for a fictitious pair and the minimum signing
   satisfies it. For pairs together in at least one row, choose exactly
   those AA chords actually present with such an uncut occurrence. Each
   is an edit because equal crossing signs need an opposite sign on the
   chord. Try every subset of at most i such chords and both signs on
   each. At every uncut occurrence require the first crossing to have
   sign opposite to the chord. This too preserves the given signing and
   suffices for the triangle. The tests may strengthen the requirements
   for alternatives but always preserve the given minimum choice.
4. The set `good` contains the crossing vectors satisfying these requirements,
   initially ignoring Y. The original choice is included for the actual
   data. All vectors in `good` keep the AA signs unchanged. Complementing
   such a vector also works for the AA requirements when every AA edit
   is reversed. This preserves internal triangles without any assumption
   that AA edits can be reversed one by one. Allow every p compatible
   with the signs on the chosen chords. The respective positive costs
   are p + popcount(k) and i − p + d − popcount(k).
5. For each case, take the union of `ok(k)` over `good`. It includes
   every OO sign vector that could belong to the given minimum signing.
   Remove covered vectors in increasing cost order over the two lists,
   evaluating `ok` afresh on the complementary crossing vector. The cost
   at which the union empties is an upper bound for the minimum,
   as no OO sign changes. This proves the table even if an enumerated
   choice of OO signs violates triangles elsewhere. Such choices only
   enlarge the set of tests. The last column counts nonempty cases
   of the resulting search over board, Y, distinct partition constraints,
   chosen chords and their signs, i and p.

## Replay

Run `python3 -B Replay.py` here, with assertions enabled. This regenerates
the table and applies [Edits.py](Edits.py) to the transport rows after
restricting parent IDs and original crossing counts by Original5. At this
stage alone 135,629 rows fall to 86,231. The first failing tests are
400 shared negatives, 8,625 positive chords, 1,659 negative chords,
25,039 bipartite splits, 13,225 board cases and 450 stars. All 119 parents remain. The bipartite
test removes 21 of the 85 doubly tight rows at H = 40, leaving 64 and the
single doubly tight row at H = 37 for subsequent tests. Further tests
in the surrounding round may overlap any of these counts.
