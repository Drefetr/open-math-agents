# Triangle rank and light stars at order 25

Let Q be an edge-minimal obstruction to colouring the edges red and blue
with no monochromatic triangle. Count degrees, links, common neighbours
and triangles **in Q**. Discard isolates. Assume Q is K₄-free of order 25.
Under the [Round 3 interface](../round3/Interface.md) and
[neighbour caps](../round3/Local.md) its edge count M is 108 through 111,
its excess E_Q = 2M−200 is 16 through 22 and its degrees are 8 through 12.
These numerical imports use the host hypotheses. Minimality arguments
below concern a single Q. Extra induced edges need not belong to Q.

## Strict rank

Write T for the triangle count and g = T−M. The triangle-by-edge matrix
has full column rank over the reals for **every** choice of positive
incidence weights. A nonzero kernel vector signs its support with both
signs on every touched triangle. Colour the remaining graph by minimality
and use the signs on the support. This would colour Q.

In particular g ≥ 0. For a nonempty proper edge set S, at least |S|+1
triangles meet S. Indeed equality at |S| would give an invertible square
block. Colour the complement and weight each untouched row to balance
its signs. This nonzero complementary kernel vector extends by solving
the square block, a contradiction.

Apply the equality case of [Rank](../../active_contacts/Rank.md) to Q.
At g = 0, writing nᵢ for its degree counts, we would have

    150 ≤ 5 n₉ + 12 n₁₀ + 19 n₁₁ + 26 n₁₂ ≤ 13 E_Q / 2 ≤ 143.

Thus **T ≥ M+1**. The mixed prices of [TenPrice](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md)
cancel at the two ends. With tᵥ link edges, the local slack is
488 + 1680(dᵥ−8) − 104tᵥ plus incident mixed prices at eights and minus
them elsewhere. Since Σ tᵥ = 3T, the exact sum is 1524 E_Q − 19000 − 312g.
Its ceilings for M = 108, 109, 110, 111 are 5072, 8120, 11168, 14216.
Each additional unit of g lowers the ceiling by 312.

## Colour and degree hypotheses

Every edge has codegree at least two. A good colouring after deleting it
must block each colour on restoration. Every link is triangle-free and has
at least two uncut edges in every bipartition. Otherwise colour opposite
parts of the spokes oppositely, choosing the orientation to avoid the
single possible uncut edge in a good colouring after deleting the root.

The light-star tests use degree eight for light, ≥9 for heavy, ≥10 for
large. The local tests of [TenPrice](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md)
and [No13](../../simultaneous_selection/transition/No13.md) give the
following necessary conditions, independent of total excess.

* A light-light edge has codegree at most three and at most one common
  light neighbour. An edge with a light end has codegree at most four.
* At an eight-nine edge the pair (codegree, number of common heavy
  neighbours) avoids (3,0), (4,0), (4,1), (4,2). A nine-nine edge
  cannot have codegree five. Use the tests at both ends.

Every good colouring of Q−v gives a link word blocking all assignments
to the spokes of v. The [pair filter](../../simultaneous_selection/transition/No14.md)
preserves every such word by induction. Freeze the edges away from two
adjacent light stars in the actual colouring. All legal joint recolourings
still give actual words. The tested projected families can be shrunk
while retaining the original strings, providing the required support.
Consequently a two-edge path missing the all-red prescription after
filtering fails in Q−v. This implication suffices, with no converse.
By [Path19](../round3/Path19.md) any induced failure containing this path
has at least 20 vertices. Hence at most four further vertices are omitted.
The restoration test in that failure applies to vertices off the path.

## Parity of repeated edges

Join the T triangles by one auxiliary edge for each edge of Q of
codegree two, joining its two triangles. This graph is a forest. A cycle
would give a proper set S of these edges with exactly |S| touched
triangles. The set is proper since 3T > 2M.

For a tree with k triangles call its k−1 joining edges internal and the
other occurrences boundary. Fix colours on all boundary edges. Flip the
colour of each boundary occurrence at odd depth, rooting the tree
arbitrarily. The internal edges can be coloured exactly when the resulting
k+2 occurrences contain both colours. To see this, write NAE for the
condition that a list contains both colours. Eliminating a joining colour
x from NAE(x,A) and NAE(x,B) gives NAE(A,flip(B)). Indeed failure means
A and B are monochromatic in opposite colours. Remove leaves successively.
The argument permits repeated variables in the boundary lists.

For k ≥ 2 delete all internal edges of that tree. Exactly its triangles
disappear. In **every** good colouring of the remaining graph, the
adjusted boundary list must be monochromatic, or Q could be coloured.
Such a colouring exists by minimality. It follows that

* all occurrences of a given boundary edge in the tree have the same
  depth parity,
* each distinct boundary edge must be the uniquely coloured edge in
  some triangle outside the tree under that colouring. Otherwise flip
  it and extend. A leaf has two distinct boundary edges, so the flip
  really does break monochromaticity.

In particular each edge of codegree ≥3 meets at least two distinct trees.
In a link, a cycle with all spokes of codegree two is impossible. A cycle
with exactly one spoke of larger codegree must be odd. Its consecutive
triangles form a path of length one less than the cycle length in the
forest, with the larger-codegree spoke repeated at the two ends.

## Common-neighbour rank when g = 1

For a nonedge xy put Pₓᵧ = Q[N(x) ∩ N(y)]. Let qₓᵧ be its edge count
minus its vertex count plus its number of bipartite components, including
isolates. At **g = 1**, either at most one unordered pair has positive q,
or exactly three pairs do, the opposite pairs of a unique K₂,₂,₂.
All positive values are one. In particular Σ qₓᵧ ≤ 3.

Indeed the unsigned vertex-edge incidence matrix of Pₓᵧ has right nullity
qₓᵧ, by alternation in the left kernel. A right kernel vector w lifts to
a dependency on the unit-weight triangle rows by giving xuv and yuv
coefficients wᵤᵥ and −wᵤᵥ. Each lifted space injects. With g = 1 all
nonzero lifts have the same support. Two contributing pairs cannot share
an endpoint x, since in each lift the rows avoiding x all contain the
other endpoint and two neighbours of x.

For disjoint contributing pairs xy and zw, every supported edge in Pₓᵧ
therefore joins one of z,w to a vertex u outside both pairs. Balance at
u forces both zu and wu into the support, and balance at z requires two
such vertices u,u′. These six vertices give K₂,₂,₂ with parts xy, zw,
uu′. Each opposite pair yields a lift from the four-cycle in its common
graph. Different copies have different eight-triangle supports, impossible
in a one-dimensional dependency space. A fourth pair together with xy
would produce another copy. This proves the claim.

More generally all triangles belonging to any K₂,₂,₂ together number
at most 8g. Choose a basis among their alternating eight-row dependencies
for the span of these dependencies. Their supports cover every such row.
