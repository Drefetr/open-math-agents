# A common degree-three root under changes of both signs

Use the actual sides on $F$ as in [Transversals](Transversals.md).
Suppose $v$ has degree three on both sides of a good signing. Let
$U$ be its old bare neighbours and $R,B$ its old red and blue
neighbours, with $W=R\cup B$. Then $|R|=|B|=m=3-|U|$.

**Dichotomy.** Either some good signing on $F$ gives degree at most
two at $v$ on a side, or all the following restrictions hold.

* If $W$ is nonempty then $m=2$ or $3$. The host link $G[W]$ is
  bipartite on $R,B$. Orient blue edges from $R$ to $B$ and red
  edges from $B$ to $R$. The result is strongly connected.
  For fixed signs off $v$ the only choices at $v$ are the original
  one and its complete reversal.
* Every $w\in W$ has at least **seven marked neighbours** in $F$,
  counting $v$. At least **two in each shore** have at least
  **eight**. If $m=3$ and one member of a shore has only seven,
  the other two see all three opposite vertices, in opposite
  colours at each. These colours are individually forced under
  the local changes specified below.
* The same bounds hold after repeatedly removing vertices outside
  $\{v\}\cup W$ with at most seven remaining ambient marked neighbours.
  In particular there is an induced set of marked vertices with
  explicit internal degree bounds and prescribed contacts to $W$.

Here the first branch is a reduction to the [degree-two
problem](../Folding/Paired.md), which still has open cases.
This is a theorem about signings. No assertion that all actual
signings have minimum degree three follows from a single signing.
The case $m=0$ has no marked incident edge in $F$ and is separate.
If $F$ omits just one vertex $r$ in a completed first failure,
then $m=0$ requires the additional bare edge $vr$. Indeed all old
spokes are bare, so $vr$ cannot be marked, and ambient degree
three is impossible by [the completion bound](../Folding/Paired.md#3-exclusion-in-a-completed-first-failure).

## 1. Changing the signs at the root

Assume that no good signing lowers either degree below three.
Since the two degrees sum to six they must stay balanced. An
edge inside $R$ must be blue, one inside $B$ red. Orient the
cross edges as above. A set of spokes can be flipped exactly
when its endpoints in $W$ are closed under outgoing arrows and
contain no same-shore edge. This is the triangle test at $v$.
In particular every vertex must have an outgoing arrow, or a
singleton flip would be possible.

For $m>0$ there is a directed cycle of length four or six, excluding
$m=1$. If a cycle spans $W$, any two members of one shore share
a cycle neighbour, so K₄-freeness excludes all same-shore edges.
Otherwise $m=3$ and a four-cycle leaves one vertex $r$ of $R$
and one $s$ of $B$ outside. Suppose a same-shore edge joins $r$
to a cycle vertex. Then $r$ sees neither cycle vertex of $B$
by triangle-freeness of the link, so $r\to s$ is compulsory.
Now $s$ points to a cycle vertex of $R$, and hence shares a
neighbour with both cycle vertices of $B$. Thus $s$ has no
same-shore edge to the cycle. The cycle together with $s$ can
be flipped, contradicting balance. This also works exchanging
the shores. The link is bipartite.

Every successor-closed set now gives a legal flip. Take a sink
strong component, remove it and repeat. Each initial union in
this order is successor-closed, so each component separately
has equal numbers from both shores. It therefore contains a
cycle and has at least four vertices, since there are no opposite
arcs on a single edge. At most six vertices are available. This
proves strong connectivity and the claim about the only two
choices. Conversely a strongly connected cross orientation with
no same-shore edges permits just these two flips when other signs
are fixed. It need not stay so under changes elsewhere.

## 2. Change an entire shore simultaneously

Fix a shore $R$ and let $w\in R$. Put
$$
 D_w=N_G(w)\cap B,\qquad
 V_w=\{a\in F\setminus\{v\}:wa\text{ is ambient marked}\},
 \qquad L_w=G[V_w].
$$
Here $|D_w|=2$ or 3, $D_w$ is independent, and $L_w$ is
triangle-free. A feasible labelling of its vertices assigns a
colour to each edge $wa$ such that no edge $ab$ of $L_w$ has
the same colour as both labels at $a,b$. It is exactly the
condition for splitting the triangles at $w$ away from $v$.

Any such assignments at **all** $w\in R$ may be made independently.
No triangle uses two vertices of $R$, and the edges opposite the
centres stay unchanged. The original red spokes from $v$ to $R$
and blue spokes from $v$ to $B$ still work regardless of the
assignments. By §1 the new orientation must remain strongly
connected. In particular every vertex of $W$ must still see both
edge colours in this link. Two restrictions follow.

1. At each $w\in R$, every feasible labelling takes **both**
   colours on $D_w$. Neither assignment constant there can work.
   These are the two [star tests](Transversals.md#2-two-families-and-a-precise-test-for-a-marked-spoke)
   at $w$, one for each choice of the root signs. All other old
   neighbours of $w$ except $v$ belong to the corresponding $T$,
   since $w$ cannot see $U$ or another member of $R$. Bare
   neighbours of $w$ are isolated in the link and retained.
   Hence each of the two alternating-walk obstructions must exist.
2. At each $z\in B$ there is a $w\in R$ whose local labellings
   all give $wz$ red, and a different $w'\in R$ whose labellings
   all give $w'z$ blue. Otherwise choose labellings independently
   to make all contacts of $z$ have one colour. This contradicts
   §1. The same holds with $R,B$ exchanged.

Here **forced** always means with the edges of $L_w$ fixed.
Restriction 2 does not follow from testing the spokes separately.

## 3. Why seven and eight occur

For a triangle-free edge-coloured graph $L$ and an independent
$D\subseteq V(L)$, call a vertex labelling feasible when it avoids
the monochromatic incidences of §2. The following elementary facts
will be used.

**Nonbipartite case through order six.** There is a feasible
labelling constant on $D$. Moreover there are at least two feasible
labellings if the constant-on-$D$ constraint is removed.

Indeed the graph contains a five-cycle. Complete it, adding a sixth
vertex if needed, to the graph with paths $x,a,b,y$ and $x,c,y$
and $x,d,y$, keeping $D$ independent. The sixth vertex has at most
two neighbours on the cycle and they are nonconsecutive. If it
has one, choose the other from the two adjacent distance-two
options, at least one outside $D$. If none, choose two nonadjacent
vertices outside $D$, possible since at least three cycle vertices
are outside. Give added edges arbitrary colours. If $D$ lies
in either part of $\{x,y\},\{a,b,c,d\}$, give the parts opposite
labels, using the colour opposite $ab$ on the second. Otherwise
$D$ must be $\{x,b\}$ or $\{y,a\}$. In the first case give
$\{x,b,y\}$ the colour opposite $by$ and the other vertices the
remaining colour. The second case is symmetric. The first partition
and the partition with $b$ moved always supply distinct assignments
without the constraint, even on the original five-cycle.

**Bipartite case.** The two proper labellings have complementary
values everywhere, so no single vertex is forced. Through order
five at least one feasible labelling is constant on $D$. To see
this, suppose both constants fail. By the implication test we
need an odd alternating walk from $D$ to $D$ starting and ending
in each colour. Choose shortest such walks for each start colour.
They have no internal member of $D$, since one could take an odd
prefix or suffix with that same start and end colour. A repetition
of a vertex would give an even segment removable by bipartiteness,
so these are paths. Each has length at least three and hence
exactly three through order five. Its two internal vertices lie
in different shores outside $D$. The two paths require different
edges in each of the three positions when both run from the same
shore to the other. In order at most five one of the four classes
(inside or outside $D$ in each shore) may have size two and the
other three must be singletons. Doubling only one class leaves
an unchanged edge position. This is impossible.

Apply these facts to $L_w$. By restriction 1, $|V_w|\ge6$.
If equality holds the link is bipartite and **no** contact colour
is individually forced. Restriction 2 therefore requires at least
two vertices of each shore with $|V_w|\ge7$. Counting $v$ gives
the asserted degrees. When just two members of one shore can
supply forced contacts, both must supply opposite forced colours
at every vertex of the opposite shore.

The distinction is necessary locally. On a six-cycle with alternating
edge colours and $D$ an antipodal pair, the two length-three paths
forbid both constants, but proper labellings reverse both endpoints.
On seven vertices take edges $01,12,23,34,40,60,62,56$ in that order
with colours $R,R,B,R,B,R,R,B$ and $D=\{1,5\}$. The two pentagons
force 1 and 6 blue, and $56$ forces 5 red. For example use red on
$0,2,5$ and blue elsewhere. These examples concern the individual
link conditions alone.

## 4. Removing exterior vertices

For completeness, any colouring of the edges of a triangle-free
graph of order at most seven has a feasible vertex labelling.
Bipartite graphs admit proper labellings. If the shortest odd
cycle has length seven, it spans and has no chord. Alternate
labels except across one chosen edge, where both labels are
opposite the edge colour.

In the remaining case fix a five-cycle, indexed modulo five.
The graph is a subgraph of a blow-up of this cycle, placing
each of the at most two extra vertices at an index whose two
neighbour indices cover its cycle neighbours. Each such neighbour
set has size at most two and is independent. If the extra vertices
are adjacent they need adjacent indices, and their cycle neighbour
sets are disjoint. When one sees two cycle vertices, relabel them
$1,4$ and use index 0. The other's possible contacts are contained
in $\{0,2\}$ or $\{0,3\}$, allowing index 1 or 4. For two singleton
contact sets, put the first contact at 0 and the other at 1 or 2
up to reflection. Use indices 1 and 0 in the first case and 4
and 3 in the second. Empty contact sets are free. At least three
cycle classes are singletons, so some two consecutive ones are
singletons. Alternate the class labels except on that pair, choosing
their common colour opposite to their edge. This proves the claim.

Now delete exterior vertices as in the dichotomy, always counting
marked contacts in the original ambient sense. Any good signing
of the surviving graph extends in reverse order. The triangles to
split at an insertion use two among at most seven marked contacts,
so the preceding result applies. None of the deleted vertices was
an old marked neighbour of $v$. Consequently any reduction at $v$
using the smaller signing persists on returning to $F$. Bare
spokes are fixed and can be counted throughout even if a bare
neighbour was temporarily removed. Equivalently work throughout
with the marked relation only and retain the original $3-m$ bare
contribution to the degree at $v$.

Thus in the branch with no degree reduction one can require
simultaneously the bounds of §3 on $W$ in the final remainder,
and at least eight internal marked neighbours at every remaining
exterior vertex. For example if $W\ne\varnothing$ this rules
out the entire branch when the marked graph on $F$ has maximum
degree at most seven. No assertion that these vertices are members
of a minimal noncolourable witness is needed or implied.

[links.py](links.py) checks the root classification, the small-link
bounds and the two explicit link examples by direct enumeration.
The proofs are independent of the computation.
