# Reorienting the crossings with fixed exterior signs

This test excludes 1,866 of the 42,741 zero-cut routes in
`integration/round3/v3/RouteInput.csv.gz` on its own. The remaining
40,875 still project to all 92 IDs. The test uses no completed-host
degree or X value.

## Transfer rule

Take the original changed set and an orientation minimizing the total
number of positive edits as in [Canonical](../transition/Canonical.md)
and [BeforeCompletion](../transition/BeforeCompletion.md). Assume c=0,
so every original marked crossing is edited. Write d=c₀, i=(e₀−e)/2,
p=plusAA and q=plusAO. Thus p and q count positive AA and crossing edits
respectively. The following entries are upper bounds for q. A dash
means the test is unused. The entry −1 excludes the indicated p.

| d | i=0 | i=2, p=0 | i=2, p=1 | i=2, p=2 |
|---:|---:|---:|---:|---:|
|3|—|1|1|−1|
|4|—|2|2|0|
|5|3|3|3|0|
|6|3|4|3|2|
|7|4|4|4|2|
|8|5|—|—|—|
|9|6|—|—|—|

For c=0, `ZeroBoard.fails(i,d,p,q)` tests precisely these upper
bounds. Apply it only to the minimum orientation. A violation removes
the entire transport because all other variables are absent from the
argument. Every tie for the minimum cost is allowed.

## Common board and signs

As in [Edits](../round3/Edits.md), make a board B with the exterior
O as rows, A as columns, and the d original marked crossings as
occupied positions. Omit empty rows and columns. Each column has at
most five occupied positions by the eight internal marked neighbours
and degree cap thirteen. A mixed triangle consists of two positions
and a chord between their rows or columns. Every triangle meeting an
edit must contain both signs. Keep the signs on all OO edits fixed.
By [SmallCut](../transition/SmallCut.md), c=0 leaves no retained marked
exterior vertex. Thus every OO chord appearing in a mixed triangle
has a sign. A retained AA chord requires opposite crossing signs in
each occurrence. An edited chord forbids both crossings being its sign.

To test a minimum orientation we may impose extra requirements which
it satisfies. The cost p+q is still minimal among reorientations
satisfying those requirements, provided each is valid with the actual
fixed OO signs. The following argument covers **every** given minimum,
without choosing a tie-break rule.

1. Generate boards by [SmallCut.py](../transition/SmallCut.py).
   Adding a position in an existing or new row and an existing or new
   column generates every board. To require connectivity of the
   incidence graph, disallow adding a new row and column together
   after the first position. A spanning tree gives such an order
   followed by the other positions. The permutations in the canonical
   form identify only boards related by row and column permutations.
2. Generate OO chords Y with `exterior(B, False)` from the same file.
   Start with all pairs sharing a column, branching on the omission
   of each pair sharing multiple columns. From each triangle on rows
   sharing a column require some chord omitted by K₄-freeness. The
   resulting omitted sets include one contained in the actual omitted
   set and agreeing on every multiple-column pair. Discarding a set
   when one can restore a single-column pair preserves this property.
   Thus Y can contain extra single-column chords. Each extra chord has
   just one occurrence, so give it any sign that permits the given
   crossing signs. It imposes only an extra local restriction. No
   triangle entirely in O needs testing since actual OO signs stay fixed.
3. Among potential AA chords sharing a row, exclude those whose two
   columns contain two common rows joined by Y, which would give a
   four-clique. An extra OO chord could not cause this test. Enumerate
   the subset J of edited AA chords appearing on the board, of size
   w≤i. For each partition of crossing positions into two parts per
   row, include every remaining AA chord whose occurrences all have
   crossings in different parts. Taking the given signing's partitions
   includes every actual retained chord. Reversing the two parts in
   one row has no effect on the list, so fix one bit per row here.
   The subsequent cost search ranges over all crossing signs.
4. When i=2 and d≤5, remove at least one chord outside J from every
   triangle of AA chords sharing a row. The four-clique prohibition
   permits doing so without removing actual chords. Try all such
   choices. Elsewhere allow the extra chords even if fictitious
   triangles result. The retained list is used solely to require cuts
   in the corresponding rows. All imposed cuts still admit the given
   minimum for at least one enumerated list.
5. At i=2, if any triangle in A meets an edit, it contains both
   edited AA edges and requires opposite signs there. In the tied
   case impose exactly this, even for edited AA edges absent from J.
   Thus p=1, and when w<2 any assignment on J can be extended with
   opposite AA signs. If no triangle in A meets an edit, both edited
   AA edges must occur in mixed triangles because they were marked
   originally. Hence w=2 and we also try the free case allowing either
   sign on each edited chord. In each applicable case the condition
   handles every original triangle within A. This is why reversing
   only all AA signs together would miss some cheaper alternatives.

For each crossing bit vector k satisfying the cuts, `ok(k)` is a bit
set indexed by sign assignments on Y. Every equal pair of crossings
forbids precisely its common sign on that OO chord. Intersect all
these restrictions, including multiple occurrences of a single
chord. Test the edited AA chords on every occurrence by the same rule
for each admissible AA signing. Collect the union of compatible Y
assignments for each (p,q). At cost p+q retain every pair whose set
contains an assignment absent at all strictly smaller costs. At i=0
the single pass in increasing q suffices. If the crossings can all be
opposite on every pair in the cuts and OO occurrences, the smaller
side of this bipartition is positive at cost at most ⌊d/2⌋ for every
OO assignment.

With i=2, include disconnected boards. With i=0, each incidence
component may be signed separately with the same fixed OO signs.
Indeed every mixed triangle uses positions of a single component and
there are no edited AA chords. Costs add. Below size five the conflict
graph is bipartite since triangle-freeness follows as in Edits. The
last recurrence in the checker combines the connected bounds over
every composition of d. The caps in the table include that calculation.

For example, with three crossings in one row and two freely edited AA
chords forming a path on the three columns, both positive AA chords
and all negative crossings satisfy the local mixed triangles. Giving
both chords negative signs and only the central crossing a positive
sign saves one edit. This illustrates the minimum test in a local
relaxation. No existence of a host is implied by a table maximum.

Run `python3 -B simultaneous_selection/round5/ZeroBoard.py` from
`order67_unified_interval`. The checker uses integer bit sets and
assertions. At i=0 the successive connected board counts are
12, 31, 65, 175, 441. At i=2 the successive unrestricted counts are
6, 16, 34, 89, 208. This enumeration and transfer are outside Lean.
