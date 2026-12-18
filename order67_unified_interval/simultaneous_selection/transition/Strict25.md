# A strict triangle count through excess 24

**Lemma.** Let Q be an edge-minimal graph that admits no red/blue colouring
of its edges avoiding monochromatic triangles. Suppose Q is K₄-free, its
degrees after discarding isolates lie between eight and thirteen, its
order n is at least 25 and its degree excess E above eight is at most 24.
Then the number T of triangles satisfies

    T ≥ M+1,   M=4n+E/2 the number of edges.

This applies to every individual witness at a=25 through 34 in the
original 33-high case and to every witness surviving a nonterminal
deletion. A witness has either order a or order a−1 by Restarts.md.
Outside order 24 it has order at least 25 and excess at most 24.
At a=24 use the earlier Strict.md directly.

## Star assignments

Use the matching construction of critical_transfer/Strict.md, Sections
1–3. Here are the details that must still hold when degrees reach
thirteen. The triangle-edge matrix has independent columns over the reals
by the usual signing and minimality argument, so T≥M. Assume equality.
A nonzero determinant term gives a bijective assignment of each edge
to a triangle containing it. For each edge draw arcs to the other edges
of its assigned triangle. A directed even cycle permits alternating colours
there, extending backwards by colouring any edge opposite a coloured
successor. Remaining edges admit a good colouring by minimality. Every
triangle was assigned and each coloured edge sees an opposite successor,
so this would colour Q.

At each vertex x, its link positions y have successor i when xy is
assigned xyi. Every weak component of this **star** has one directed
cycle with trees feeding it. Cycles have odd length at least five since
the link is triangle-free, and there are at most two cycles per star.
Reversing one star cycle by reassigning each spoke the previous spoke's
triangle is a new bijection. At every other star only one position can
change its successor. More precisely, reversing at y changes the star
at x only when x is on the reversed cycle, and only at position y.

Choose a bijection minimizing the number s of stars with two cycles.
Let D count edges whose position is on a cycle at both ends and Z those
on a cycle at neither end. Counting all cycle positions gives

    M+D−Z ≥ 5(n+s).                                           (1)

For such a double edge xy put i for the third vertex assigned to xy,
j for the predecessor of y at x and k for the predecessor of x at y.
The three triangles xyi, xyj, xyk are distinct since their owners are
xy, xj, yk. Reversing at y changes y→i to y→k at x. Remove position y
in the x-star. The remaining tree containing the cycle path from i to j
is called the main tree. If k is outside the main tree, one of two
events occurs.

* If k belongs to a different original weak component, the change drops a
  cycle at x, including when k is in a tree feeding the other cycle.
* Otherwise the old path from k first enters the cycle at y. The new
  cycle uses only y and positions originally off the cycles. It has
  length at least five. This is a switch at x. A switch requires an
  original one-cycle star since a second cycle would require at least
  5+5+4=14 positions.

At least one direction at xy permits a switch or a drop. Otherwise
the two main trees both contain i,j,k. Release the three named triangles
and the triangle assignments on tree edges in both main trees. These
two tree edge sets use disjoint triangles, since the tree at x avoids
y and vice versa. Assign the three named triangles in any order to xy,
the corresponding x-spoke and the corresponding y-spoke. Orient each
tree towards that chosen spoke and assign each other position's spoke
its outgoing tree edge triangle. This is a bijection since the only
old assignment leaving each main tree was its predecessor spoke toward
the removed position. Two of i,j,k have even tree distance at x. Using
these two for xy and the chosen x-spoke gives a directed cycle of length
two plus that distance, a contradiction.

## Gains across all reversals

Let J count doubles admitting a switch, choosing one switch per such
double. For the D−J others choose one drop each. In each individual
reversal the number of drops is bounded by the number of gains of a
second cycle, by minimality of s. Different charged drops in a single
reversal affect distinct stars. At a one-cycle star of degree d,
any gain must change an off-cycle position. The original cycle remains,
and the new one gives a path of at least four arrows into the changed
position from off-cycle descendants before the change. In the rooted
forest on at most d−5 off-cycle positions, at most max(0,d−9) positions
have at least four strict descendants. For example list descendants
before ancestors. The first four entries cannot have four descendants.
Each such position determines the initiating vertex and at most one
reversal at that vertex. Thus

    D−J ≤ G = sum over single stars of max(0,d−9).
    D−J ≤ 13s.                                               (2)

The second bound counts positions at the stars losing a cycle.

## Interior positions

In a one-cycle star mark each cycle position at which at least four
off-cycle positions first enter the cycle. There are at most m(d)
marks, where m(8)=0, m(9)=...=m(12)=1 and m(13)=2. These bounds
also apply after any switch at that star. A switch at x charges a
distinct original mark y. The drop chosen at every other double
charges one position on a two-cycle star.

For each chosen switch consider the new cycle at x in the corresponding
single reversal at y. The two positions u at distance two on this cycle
on either side of y are distinct. They were off-cycle at x. Distinct
chosen switches at x use disjoint sets of such positions because the
old off-cycle branches first enter different marks. Each u shares a
link neighbour with y, so u is nonadjacent to y by triangle-freeness.
The u-star is therefore unchanged. At most 2Z of these directed
incidences (x,u) in all have xu originally off-cycle at u.

For every other incidence, xu is now double. Thus at the unchanged
u-star we can charge a mark at position x or a position of a two-cycle
star, unless u is marked in the new x-star. Charges at u are distinct
and unused, since xu was originally off-cycle at x. In the new x-star
the original cycle apart from y now feeds into y, so y is still marked.
A second mark at u would require d=13, both old and new cycles of length
five, and every one of the four positions outside their union feeding
into u before reaching another new cycle position. All these positions
also fed into y originally, since successors other than that of y
did not change. Thus y was the only original mark at x. It accounts
for the only chosen switch there. In this exceptional case charge
the one possible lost incidence to the unused second unit of m(13).
We obtain

    3D−2(D−J)−2Z ≤ m+13s,   m = sum over single stars of m(d).

By (1) and (2) it follows that

    3n−3E/2+2s ≤ m+2 min(G,13s).                            (3)

## A short contradiction

Let t be the sum of d−8 on single stars. Then t≤E−2s. Write h for
the number of single stars of degree 9 through 12, inclusive. The
per-degree bounds give

    m+2G = 2t−h,           m ≤ (2t+3h)/5.

If s=0, (3) gives 3n−3E/2 ≤ m ≤ E, impossible. Otherwise using the
first bound in (3) gives 3n−7E/2+6s+h ≤ 0. Since n≥25 and E≤24,
we need s=1, h≤3. Now t≤22, and the second bound gives m≤53/5.
But (3) requires at least 3·25−36+2=41 on the right while
m+26 ≤ 53/5+26 < 41. This proves the lemma.

## Transfer to the union

Let R be the critical edge union, with triangle count T_R. Then
T_R ≥ |E(R)|+1. Indeed, choose any witness Q. The triangle-edge
matrix of R has independent columns, by restricting a prospective
signing to a witness that it touches. Columns of edges outside Q
are independent and vanish on all Q triangle rows, so at least as many
additional triangle rows as additional edges are needed. The same
argument transfers any larger surplus available for an individual Q.

For a nonspanning witness on A minus x let p be the degree of x in R
minus eight. At most one extra edge inside A minus x can lie outside Q
in R, since its induced excess there is at most 16 and Q has excess
at least 14. A critical witness through x has at least ten triangles
at x by the eight- and nine-link bounds. They are disjoint from Q.
Therefore

    T_R−|E(R)| ≥ 1+10−(8+p)−i,

where i counts those extra edges inside A minus x. In particular the
surplus is at least three at E=22 and at least two at E=24. At E≤20
every witness spans A.
