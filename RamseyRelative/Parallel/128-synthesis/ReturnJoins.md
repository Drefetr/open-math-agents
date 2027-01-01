# Joining two links to buy one unit of cap

A short-path obstruction can pay for a smaller-cap graph.
Remove two vertices, even adjacent ones, and add contacts
between their remaining neighbours. The contacts prevent
simultaneous blocking of both returns. We can do this if
one remaining link is bipartite, with no condition on the
other, or if both are three-colourable.

In particular let $G$ have order $n=L(C)$ at the least
failing cap and put
$$
             b=n-M(C-1)-2=\Delta_1(C)+n-M(C)-2 .
$$
For **every** such pair there are at least $b$ internally
vertex-disjoint paths of lengths two through four. The edge
between the pair, if present, does not count. Section 3 can
prescribe the first steps. Section 4 applies this to the
diameter-five case of [ExchangeDiameter](ExchangeDiameter.md).
The proof uses the full order gap and no tie-break.

## 1. Two installations

Let $G$ be any four-clique-free graph of safe cap $c$.
Original safety excludes bare edges and triangles in $G$.
Fix distinct $p,q$, delete them and any further set $Y$,
and write $H$ for the remaining induced graph. Put
$$
 A=N_G(p)\cap V(H),\qquad B=N_G(q)\cap V(H).
$$
A blocker of $p$ in the remainder means an originally
bare neighbour singleton in $A$ or an edge in $G[A]$,
and similarly at $q$. A selection containing no such
blocker can take the corresponding point back if it was
originally safe. Only one point will be returned.

**One independent cover.** Suppose $X\subseteq A$ is
independent and meets every blocker of $p$. It suffices
that $G[A]$ is bipartite: use one shore and all isolates.
Require $d_H(X,B)\ge3$, including disjointness. Add every
edge between $X$ and $B$.

Every new triangle consists of one $X$ point and an edge
of $B$: a triangle with one new edge would require an
old common neighbour. The old edge was already marked by
$q$ in $G$, even if temporarily bare in $H$. There is
no four-clique because $X$ is independent and $B$ is
triangle-free, and no outside vertex can complete a
triangle on a new edge. In particular no originally bare
edge was promoted. An output safe set using $X$ misses
every originally bare neighbour of $q$ (an isolate in
$B$) and cannot take any edge of $B$. It can take $q$ back.
A set missing $X$ can take $p$ back.

There is a useful relaxation. If $A,B$ are disjoint, the
cover need only hit bare singletons and those edges of
$G[A]$ having a tip in $H$. All other edges of $G[A]$
remain bare in the output, by the triangle description.
Independence of $X$ is still in the full old link.

**Two three-colourings.** Suppose $d_H(A,B)\ge3$ and
properly colour each link with colours $1,2,3$. Give
each nonisolated vertex its singleton colour list and
each isolate all three colours. Join opposite vertices
whenever their lists intersect.

Again no new triangle uses an outside point. Two adjacent
vertices on one side have distinct singleton colours.
Their only common new neighbours on the other side are
isolates. Thus there is no four-clique, and old edges gaining
support were originally marked. Contacts between two
nonisolates and between two isolates are bare. If both
blockers are singletons the two selected points therefore
conflict. For a singleton and a pair there is a triangle.
For two pairs, their two-element colour sets intersect,
giving a bare contact. Both blockers cannot occur together.

In either installation every output safe set is originally
safe and extends by one in $G$. Thus the rebuilt graph
has order $|G|-2-|Y|$ and intrinsic safe cap **at most
$c-1$**. No equality between intrinsic and original safety
was assumed. In particular at the least failing cap,
$$
                              |Y|\ge b .                          \tag{1}
$$
A cheaper installation itself contradicts the smaller-cap
comparison. This uses strict excess over $M(C-1)$.

## 2. Exact short-path price

Work first in $G-\{p,q\}$ and fix terminal sets $A',B'$
in the two respective links. The minimum number of vertices
to delete to leave distance at least three between the
surviving terminal sets equals the maximum number of
vertex-disjoint paths of lengths zero, one or two between
them. Terminals are deletable and count in disjointness.

Take every common terminal as a singleton path and delete
these compulsory points. With the resulting disjoint sets,
use a source, the first terminals, all nonterminals, the
second terminals and a sink. Use direct first-to-second
arcs and first-to-middle and middle-to-second arcs on old
edges. Add the source and sink arcs and use unit vertex
capacities except at the source and sink. Integral flow
and vertex cut give the claim: paths of length two using
a terminal internally contain a shorter terminal path.
Shortening never introduces intersections and hitting
all shortened paths hits the originals.

With both full links this is exactly the packing number
$\lambda_{2:4}(p,q)$ for internally disjoint $p,q$ paths
of lengths two through four. If one link is bipartite
or both are three-colourable, deleting a minimum cut and
using §1 gives
$$
                         \lambda_{2:4}(p,q)\ge b.                  \tag{2}
$$
The links in this assertion omit the opposite endpoint.
In particular an unmarked point has this many paths to
**every** other vertex, including its own neighbours.
Each incident edge at an unmarked point thus lies on
$b$ cycles of lengths four or five disjoint off the edge
(the triangle case is impossible).

## 3. Paying once and prescribing first steps

Let $Z$ be any preliminary deletion outside the pair.
Compute links and paths in the remainder. If $X$ is
independent in the residual first link and hits every
remaining first blocker, only paths starting through
$X$ are needed. Take $A'=X$ and $B'$ the full remaining
second link in §2. The resulting packing has size at least
$$
                              b-|Z| .                             \tag{3}
$$
Indeed removing a further cut preserves the cover property
on surviving points. This also applies to the relaxed test
when its disjointness and support hypotheses hold before
the cut. In particular for a bipartite link either shore
with the isolates may be prescribed, independently in
each component. The packings need not be the same.

For arbitrary links one may delete a set making the first
or second bipartite, or both three-colourable. If $\eta$
is the smallest such cost (physical points counted once),
then
$$
                       \eta+\lambda_{2:4}(p,q)\ge b .               \tag{4}
$$
One may also take the cut first and charge colouring only
after it. Both are special cases of (1), which permits
one adaptive deletion for separation and colouring.

## 4. Consequence for a distant pair after erasure

Suppose removing an edge leaves some $p,q$ at distance at
least five. If that edge is $pq$, set $Z=\varnothing$.
Otherwise delete one endpoint of the erased edge outside
the pair as $Z$. In $G-Z$ there are no paths of lengths
two through four between the pair. This uses at most one
extra point and works without first locating the star of
possible exchanges.

In the two remaining links **each** odd cycle transversal
costs at least $b-|Z|$. Making both links three-colourable
also costs at least $b-|Z|$. Indeed any such deletion
suffices for §1. In particular both links are nonbipartite
and at least one needs four colours, since $b\ge2$ by
the order bound in [ExchangeDiameter §2](ExchangeDiameter.md).
If $G$ has three-colourable neighbourhoods throughout,
every single edge erasure therefore leaves diameter at most
four. If the erased edge itself has an unmarked endpoint,
(2) also bounds the distance between **its own** endpoints
after erasure by four, without any other colouring hypothesis.

The test even gives an obstruction in one actual selection.
After any further deletion keeping total cost below $b$,
choose any independent $X$ of the first link containing all
its originally bare singletons. Join $X$ completely to the
second link. The same safety proof applies. Order forces
a safe $C$-set in the output, originally safe in $G$.
It must miss $X$, or it could return $q$. Hence it contains
an edge of the first link off $X$ with a surviving tip
already in the remainder, and a blocker of $q$ at the same
time. This is the obstruction to the relaxed cover test.

## 5. Several returns with one bill

More generally delete a set $P$ of pivots and a common
additional set $Y$. Require the remaining links pairwise
disjoint and anticomplete. Choose a triangle-free graph $Q$
on $P$. For each edge of $Q$ require distance at least three
between its links in the remainder, and install either join
of §1, with either orientation, using the full blocker tests.

There is no new triangle on three links by triangle-freeness
of $Q$ and anticompleteness. Thus the triangle and four-clique
checks of §1 still apply, and a bare contact used in a pair
test cannot gain a third-link tip. The blocked pivots of
any output selection form an independent set of $Q$. Among
the rest any originally safe subset of pivots returns
simultaneously: a triangle using two pivots and a surviving
exterior point is excluded by disjointness of the links.
Writing $s_G$ for safe rank with original witnesses, put
$$
          d=\min_{I\text{ independent in }Q}s_G(P-I).
$$
Then the output has cap at most $C-d$, so for $d>0$
$$
                     |P|+|Y|\ge L(C)-M(C-d).                     \tag{5}
$$
When $P$ is independent and all pairs eligible, choose
$Q$ on $|P|\le M(s)$ indices with independence number at
most $s$. This guarantees at least $|P|-s$ returns.

## 6. A limit even with marked contacts

Suppose both links have all their edges still supported
after the opening, and the links are at distance at least
three. Consider **any** addition solely between them that
keeps four-clique exclusion and prevents the union of every
pair of opposite link edges from being safe. If the first
link contains an odd cycle of length $r$, then
$$
                             \chi(G[B])\le2r .
$$
For each point of $B$ read its adjacency bits around that
cycle. Some consecutive bits agree. Give the point the
index of one such edge and the common bit. Adjacent points
cannot share a colour: bit one gives a four-clique, bit
zero leaves the two old supported edges safe together.
This proof allows arbitrary new triangle support.

If every new contact is required bare, one opposite edge
already forces a three-colouring of the other link. The two
neighbour sets on that link are independent and their union
must meet every edge. The complement is independent too.

For a physical obstruction take two separate triangle-free
graphs as links, each with two independent universal tips
on its side. Use one tip per side as the pivots, joining
the two pivots by a bare edge. The other tips preserve
every link edge and the remainder is disconnected. Choose
one link an odd cycle of length $r\ge5$ and the other
triangle-free of chromatic number above $2r$. For completeness,
starting with an edge, repeatedly add an independent shadow
copy of the vertices, each shadow adjacent to the old neighbours
of its original, and a point adjacent to all shadows. There
is no triangle using a new vertex. A colouring with only
the old chromatic number of colours would let us recolour
every original of the new point's colour by its shadow's
colour, impossible. This supplies arbitrary widths.

These graphs defeat the blanket pair test even when marked
cross contacts are allowed. They need not defeat a test
restricted to actual maximum selections. Indeed each old
edge has only the spare tip after the opening, and that tip
cannot coexist with the selected edge. No claim of extremal
order is made.

## 7. A large drop with no gain from direct deletion

Use the same two-tip construction on two identical odd
cycles of length $r=2k+1\ge5$. Each side pays at most $r$:
taking either tip leaves at most $k$ cycle points and there
are only two tips. Both whole cycles together are safe,
including after deleting the pivots since the spare tips
remain. Both ranks therefore equal $2r$.

Colour each cycle alternately with colours one and two on
its first $2k$ points and use colour three on the last point.
After the equal-colour join each colour contributes from only
one side, paying at most $k+k+1=r$ cycle points. With both
spare tips present at most $2k$ cycle points can occur, so
in all cases the bound is $r+1$. Take both spare tips and
the first colour on one side and the second on the other
to attain it. Thus the same two-point opening gives a drop
of $r-1$ by changing the contacts. These are below-order
controls, not extremizers.

[Checks](return_joins.py) verify the physical constructions
and short-path duality. The unresolved issue is the cost
of simultaneous separation and the surviving high-chromatic
links. The argument does not establish a universal reduction.
