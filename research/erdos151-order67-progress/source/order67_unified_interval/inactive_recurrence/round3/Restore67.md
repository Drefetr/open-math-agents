# Restoring private groups after six or seven exterior choices

Let A have order 25 with minimum internal degree eight and let G be a
K₄-free graph of order 67 with no safe fourteen. A safe set avoids ambient
bare edges and triangles. Assume the internal excess
Z = Σ(d(v)−8) ≤ 30, with d(v) counting all neighbours in A, and d(v) ≤ 12.
These are the ambient bounds used in [Prices](../closure43/Prices.md) and
[RestoreOne](../closure43/RestoreOne.md).

**When A contains no ambient bare edge**, every safe exterior six has at
least 12 contacts into A, and every safe exterior seven has at least 15.
At either minimum the contacts have distinct endpoints in A. Both bare
and marked contacts count. The exterior need not be pure.

## Pair tests

Write t for the number of exterior choices, called labels, and k = 13−t.
Start with the vertices of A missed by the labels. One may also move into
this set a collection of private marked contacts, chosen independently
within each label. A private vertex sees just its own label. Call the
resulting set F. There is no bare edge or triangle across F and the labels.
Consequently F has triangle-free cap k when it has no ambient bare edge.
The order limits 14 at k=7 and 12 at k=6 are imported from
[Caps](../../pure_neighbourhoods/five/Caps.md).

Retain groups of private vertices outside F, at most one group for each
label, independent within a group. Require no ambient bare edge within F
and the retained groups taken together. Deleting any collection of labels
allows restoring the corresponding groups to F without introducing any
crossing obstruction. The following are new necessary bounds.

| k | Order of F | Maximum group size | Maximum number of groups of size two |
|---:|---:|---:|---:|
|7|14|2|3|
|6|11|2|5|
|6|12|1|0|

For each restored vertex take its neighbourhood mask in F. This is
triangle-free. A mask misses a set if their intersection is independent.

* Two members of a group may not both miss a triangle-free k-set. Three
  may not all miss a triangle-free (k−1)-set. In either case restoring
  the members after dropping their one label gives fourteen.
* For two private pairs from distinct labels, consider a triangle-free
  (k−1)-set missed by all four masks. The set together with the four
  members and t−2 remaining labels has size fourteen. A triangle must use
  one member of each pair and a common neighbour in this set. Such a cross
  edge is possible only when the mask intersection is independent by
  K₄-freeness. Hence the union of these eligible intersections must hit
  every such set.
* At each vertex of F its degree there plus the number of pairs seeing
  it twice is at most k. Indeed all its neighbours in F and both members
  of every such pair lie in a neighbourhood. Add every label except
  those of the counted pairs. The resulting set is safe and has size t
  plus that sum.
* Each vertex of F has degree at most 12 after adding the masks. The
  total available mask size is at most 8|F|+30−2|E(F)| by the internal
  excess bound and minimum degree eight on the complement in A.

[Restore67.cpp](Restore67.cpp) reuses the saturated graph generator of
Caps.cpp. From every saturation at the specified order it branches on
edge removals preserving the cap. Removing an edge can violate the cap
only on a set containing both ends. Such a violation persists on all
further removals. Every K₄-free graph with the cap has a saturation by
adding edges. Repetitions are harmless. For each base the checker takes
all triangle-free masks and unordered pairs with repetition. It tests
every possible triple via its three pairs. Then it enumerates the
required number of pairs in nondecreasing total mask size, allowing
repeated pairs, applying the four tests above. With r pairs still needed,
a next cost c requires at least rc units of remaining capacity. Build
with C++17 and assertions enabled. [Restore67.txt](Restore67.txt) records
the counts from 64, 1,961 and 215 base visits.

## Contact floors

Assume here there is no internal bare edge. Let w be the number of
contacts, z the initial missed count, and P the number of private
positions. Then z≥25−w and P≥2(25−z)−w.

For six labels, w≤12 with at most eleven reached forces z=14 and
P≥10. Any private marked contact could move to give 15, so every
private contact is bare. These groups are independent within labels.
The first row of the table permits at most 6+3=9 members, a contradiction.

For seven labels, w≤15 with at most fourteen reached forces z=11 or 12.
At 12 there are at least eleven private positions, all bare since a move
would give 13. The last row permits at most seven. At 11 there are at
least thirteen private positions. A private marked contact, if present,
can move to give 12. Every other marked private position must then belong
to its label and be adjacent to it, or another move is possible. These
remaining marked positions form an independent set by K₄-freeness, and
a bare private position has no neighbour in its label group. Thus at
least twelve usable members remain, impossible. Without any move the
middle row permits at most 7+5=12, also impossible. This proves both
floors and the distinctness at equality.

## The twenty top histograms

Apply the result to the reduced H=42 layer e=28 using the
[imported restoration theorem](../closure43/README.md). In this layer
all highs are pure and there are no internal bare edges. Let C count
the highs with at most two contacts, called cheap. Their induced graph
is triangle-free and its independent sets are safe.

There is no independent cheap seven, so C≤22 by R(3,7)=23. No cheap
vertex with at most one contact can lie in an independent cheap six.
If such a vertex exists, its cheap degree is at most six, and it has
at most thirteen cheap nonneighbours by R(3,5)=14. Hence C≤20.
At C=20 every such vertex has six cheap neighbours. These six are
independent and therefore all have exactly two contacts. Consequently
the vertices with at most one contact are themselves independent, and
there are at most five. Every one of the twenty rows in
[top_counts.csv](../closure43/top_counts.csv) has at least one such
vertex and C≥20. The sole row at C=20 has nine of them. This excludes
the entire e=28 layer irrespective of E.

## Lower layers with no internal bare edge

At 42 highs let kᵢ be the number of highs with i contacts into A.
Use an exterior triangle-free comparison in which independent sets are
safe. The arguments about the induced graph on the C=k₀+k₁+k₂ cheap
vertices still apply, including when the exterior has marked edges.
Call the k₀+k₁ vertices with at most one contact light. Write K for
the number of contacts from all 42 highs. Then

    C ≤ 22
    C ≥ 21 implies k₀+k₁ = 0 and K ≥ 104
    C = 20 implies k₀+k₁ ≤ 4, k₀ ≤ 1 and K ≥ 101
    C = 19 implies k₀+k₁ ≤ 4, k₀ ≤ 2 and K ≥ 101.

Here are the remaining arguments. Work entirely within the cheap graph.
For C=19, suppose two light vertices x and y are adjacent. Both have
degree at least five by the bound on light nonneighbours. Both have
degree at most five since their neighbourhoods are independent and
contain a light member. Put P=N(x)−{y}, Q=N(y)−{x}, and let T consist
of the remaining eight vertices outside P, Q, x and y. The two sets
P,Q are disjoint and independent separately. Each of P∪T and Q∪T has
independence number at most four, since an independent five there
extends with y or x to a forbidden six. Each is a triangle-free graph
on thirteen vertices, necessarily four-regular. Indeed, degree at
least five gives an independent five and degree at most three leaves
nine nonneighbours giving an independent four by R(3,4)=9.

Thus each z in T sees equal numbers h(z) in P and Q. Its full degree
is 4+h(z)≤6. Summing h(z) gives sixteen by the four degrees in P,
so every h(z)=2 and T is two-regular. Any vertex in P sees four
independent vertices of T. Their eight incident edges exhaust the
eight edges of T. The other four form an independent set and extend
with that vertex of P, a contradiction. Hence the light vertices
are independent both here and at C=20.

Every safe exterior five costs at least seven contacts, since otherwise
its nineteen missed vertices in A contain a triangle-free nine by
[Nineteen](../../pure_neighbourhoods/five/Nineteen.md). Thus there are
at most four independent light vertices. Two nonadjacent zero-contact
vertices have at most five common nonneighbours, since six would give
an independent triple by R(3,3)=6 and hence a five of cost at most six.
Their open neighbourhood union therefore has size at least C−7. This
is impossible at C=20 and forces disjoint degree-six neighbourhoods
at C=19. Three such disjoint neighbourhoods would require eighteen
other vertices, which proves k₀≤2. Finally

    K ≥ 126−C−(k₀+k₁)−k₀

by assigning cost three to every noncheap vertex. In particular
K=125−e−u forces C≤18 whenever e+u≥25 and the internal bare count is
zero. These refinements do not use the top layer's purity conclusion.

## One internal bare edge

There is also a conditional restriction when A has exactly one ambient
bare edge. A safe six of cost at most eleven or a safe seven of cost
at most fourteen **must miss both endpoints** of that edge. In
particular a cheap independent seven cannot use a high touching
either endpoint.

Indeed the cap-seven and cap-six one-edge bounds of
[Caps](../../pure_neighbourhoods/five/Caps.md) still give |F|≤14
and |F|≤12 respectively, even if F contains the bare edge. Suppose
the initial missed set does not contain both ends. For six labels the
only possibility is z=14 with eleven private positions. No move is
possible, so all are bare private contacts. Discarding at most one
private position removes the internal bare edge from consideration.
At least ten remain, exceeding the first table bound of nine.
For seven labels z=12 gives at least twelve private positions, all
bare, again impossible after one discard. At z=11 there are fourteen
private positions. With no possible move they are all bare. Otherwise
choose a movable private vertex and discard it, keeping the initial
missed set. The remaining positions are independent within labels by
the same argument as before since two moves would give thirteen.
If the move would put the internal bare edge inside F, discarding the
movable vertex has already disposed of that edge and leaves thirteen
private members, which is impossible at z=11. If the edge would
remain outside F, make the move instead, then discard at most one
further private position, leaving at least twelve at order 12.
Finally, when no move was possible the single discard leaves thirteen
at order 11. All cases contradict the table.

For example, by [EightBare](../closure43/EightBare.md) cheap degrees
in the exterior comparison are at most seven. If a light vertex meets
a bare endpoint it cannot lie in an independent cheap six. By the
same nonneighbour argument this gives C≤21. If any cheap vertex meets
a bare endpoint it cannot lie in an independent cheap seven, giving
C≤25 by R(3,6)=18. When C=25 all such vertices have cheap degree
seven and their seven neighbours all miss the endpoints, so the
cheap vertices meeting the endpoints are independent and number at
most six.
