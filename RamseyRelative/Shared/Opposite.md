# Changing a single row and coupling the two opposite signs

All constructions preserve the exterior. Use the notation of
[Split](../Alternating/Split.md), with $C=b+1$. Write $J=H[P]$
on a chosen sign and $A_z=N_H(z)\cap P$. Let $w,w'$ be one shore
and $c,c'$ the other, with $wc,w'c'$ missing in this sign. Thus
$A_{w'}\cap A_c=A_w\cap A_{c'}=\varnothing$.

There are two results here.

* Just **two** compatible cross edges can pay for the replacement.
  The multiplicity of admissible rows matters. There is a sufficient
  test using only alternating implications at one link vertex.
* Simultaneous obstruction to reassigning all contacts among host
  neighbours is possible, even with complete freedom to replace a
  shared contact by either of its opposite-sign triangle witnesses.
  The obstruction concerns the row tests. Both examples below also
  admit an unrelated two-vertex repair fixing every old edge off $v$.

## 1. Two choices against one opposite row

Seek independent sets $X$ of $J$ with the following properties.

1. $X$ meets every independent $b$-set in $J$.
2. $X\cup A_{w'}$ meets every independent $(b-1)$-set in $J$.
3. $X\cap A_c=\varnothing$.

Here $X$ may contain vertices with no host contact to $w$.
**Two distinct choices suffice.** Add an edge $w'c$ to $J$ with
rows $A_{w'},A_c$. The graph $T$ is triangle-free since the rows
are independent and disjoint. Its rank is at most $b$ by the top
tests. Each $X\cup\{c\}$ is an independent transversal of its
independent $b$-sets. Indeed a set missing $c$ either lies entirely
in $P$ or consists of $w'$ and a near set missing $A_{w'}$.
Apply the [five-vertex construction](../DegreeThree/Transversals.md#1-the-residual-problem)
to two such transversals. This gives order $|P|+7$ at cap $C$.
The original adjacency on $P$ has been kept. The other seven sites
may be relabelled as the five old boundary vertices off $v$ and
the two new vertices. This allows full rewiring at those five sites.

One choice also suffices if it misses $A_{c'}$. Use the joined
pair $wc$ with rows $X,A_c$, and the two transversals
$A_{w'}\cup\{c\}$ and $A_{c'}\cup\{w\}$ as in Split.

Consequently, in a failure, if even one $X$ exists then it is
unique, meets $A_{c'}$, and

* every point of $P\setminus(X\cup A_c)$ has a neighbour in $X$,
* for each $x\in X$ there is a trace in tests 1 or 2 meeting $X$
  exactly at $x$ (and missing $A_{w'}$ in test 2),
* there is an independent $(b-1)$-set missing $X\cup A_c$.

For the first two assertions enlarge or shrink $X$ by a point.
For the third, deleting $c$ from the transversal of $T$ has to
destroy the hitting property, so use its private maximum.
The argument works also with any fixed independent top-hitting
rows in place of $A_{w'},A_c$, provided they are disjoint.
The one-choice test additionally uses $A_{c'}$ as an independent
top-hitting row whose union with $A_c$ hits every near set.

## 2. A single-row implication test

Restrict the available labels temporarily to $U=N_G(w)\cap P$.
Let $B=U\cap A_c$, $D=U\cap A_{c'}$. Include all bare contacts
at $w$. They are isolated in $G[U]$ and miss both $B,D$.
Use the following two kinds of edges in $G[U]$.

* A negative edge is an edge of $J$ and forbids choosing both ends.
* A positive edge $xy$ is in the **opposite** exterior. Require
  at least one end when $x,y$ occur together in an independent
  $b$-set in $J$ or an independent $(b-1)$-set there avoiding
  $A_{w'}$, in either case missing all bare contacts at $w$.

Each edge in $G[U]$ is marked through $w$. The original choice
$A_w$ satisfies all clauses by triangle splitting, and avoids $D$.
Any solution avoiding $B$ supplies $X$ in §1. In fact a missed
top trace could gain $v,w$ safely. The only possible new triangle
uses $w$ and two members of the trace, and its opposite edge would
be positive and uncovered. A missed near trace avoiding $A_{w'}$
could gain $v,w,w'$ by the same argument. Its part with $w'$ is
already independent in $H$, $w,w'$ are host-nonadjacent and the
spokes from $v$ to them are marked. This contradiction proves
both tests. The coverage clauses are sufficient and can be
stronger than testing the traces themselves.

In this system, no solution avoiding a prescribed subset of $B\cup D$
exists exactly when there is an odd walk between two prescribed
vertices, possibly equal, alternating positive and negative edges
and starting and ending positive. Forcing an unchosen vertex on a
positive edge forces its neighbour chosen. A chosen vertex on a
negative edge forces its neighbour unchosen. A contradiction in
this closure gives the walk by reversing one chain, interchanging
chosen with unchosen. Conversely the walk gives a contradiction.
If the closure has no conflict, use all forced values and keep
$A_w$ elsewhere. A newly violated clause would have forced its
other literal. This is the [spoke implication proof](../DegreeThree/Transversals.md#2-two-families-and-a-precise-test-for-a-marked-spoke)
applied only to edges active on the relevant traces.

In a failure of repair, each directed endpoint on each sign has
one of the following two obstructions.

1. There is an odd alternating walk from $B$ to $B$. At least
   one end is in $A_w\cap A_c$, since $A_w$ itself satisfies
   the unpinned clauses.
2. There is a unique solution $X$ avoiding $B$ and a **simple
   alternating path** from $A_w\cap A_c$ to
   $X\cap A_{c'}$. Its vertices alternate between $A_w\setminus X$
   and $X\setminus A_w$, in that order. Its first edge $xy$
   has $wx$ in the chosen colour and $wy,xy$ in the opposite
   colour, with $y$ not adjacent to $c$ in the host.

Indeed in the second case §1 excludes any second solution. Pinning
both $B,D$ must be impossible, but each alone is possible. Hence
there is a path of implications from an omitted point of $B$ to
a chosen point of $D$. Starting from $B$ in $X$ and backwards
from $D$ in $A_w$ forces complementary labels along the walk.
A repeated vertex would have the same parity, so a shortest such
walk is simple. The first edge has the claimed colours, and
$w,c,x,y$ exclude $cy$ by K₄-freeness. Every positive edge on
the path lies in an actual eligible trace. If the first obstruction
does not occur then the private maxima and domination requirements
of §1 apply also to this forced solution, even outside $U$.

## 3. Opposite triangles can force a shared contact at every pair

Consider the following more flexible test than splitting the original
rows. On each sign one may choose **all four** independent rows
$X_w\subseteq N_G(w)\cap P$ anew. Require each to meet all top
traces, and each same-shore pair jointly to meet all near traces.
Call two opposite rows compatible if disjoint. Any three compatible
cross pairs pay by the joined-pair construction of Split, taking
the middle edge of the resulting three-edge path as the joined
pair. This test can fail on both signs even with full knowledge
of both exteriors.

Use the small 14-vertex part with both diagonals of
[Example](../Alternating/Example.md), with guards $g_w$, switches
$d_{ij}$ and the prescribed alternating link. A private pair is
a bare edge with left endpoint joined to $p$. For each link
edge $wc$ on its **missing** sign $h$, make a private right
vertex $x$ and join it to both $w,c$ in $h$. Use the following
pentagon separately at each endpoint, reusing this $x$.
Every other vertex of the pentagon is a fresh private right
vertex. Write $k$ for the opposite sign.

| Edge around the pentagon | $xy_1$ | $y_1y_2$ | $y_2y_3$ | $y_3y_4$ | $y_4x$ |
|---|---|---|---|---|---|
| Colour | $k$ | $h$ | $k$ | $h$ | $k$ |
| Colour to $w$ at the first vertex | $h$ | $k$ | $h$ | $k$ | $k$ |

Here $w$ denotes the endpoint of this particular pentagon.
For each of its three edges $ij$ of colour $k$, make an event
$t$ with bare edges to $g_w$ and the left mates of $i,j$.
In the near-only version also join $t$ to $g_{w'}$.
There are 36 private pairs so far and 24 events.

**Control pairs.** For $l$ events put them in any order. Make
$l-1$ private pairs indexed by the nonlast events. Each right
endpoint sees its own event, each left endpoint sees every other
event. Make five further private pairs indexed by $p$ and the four
switches. Their right endpoints see every event and their left
endpoints see the indexing vertex (already so for $p$). There
are no more edges. These controls use linearly many pairs in
place of the pairwise controls of [Demands](../Alternating/Demands.md).

The closed construction has $m=64$ private pairs in total, order
166 and safe cap $C=5+m=69$. All edges outside the small marked
part and the specified coloured edges are bare. The vertex $v$
has no new neighbours. Every new triangle is a link-edge triangle
with a centre or a triangle from a pentagon edge and its endpoint
$w$. These triangles split, and the graph is K₄-free.

**Safety.** At most five old vertices and at most one endpoint
of each private pair are possible. With $j>0$ events, at least
$j-1$ control pairs are empty. For $j\ge2$, every selected nonlast
event empties its indexed pair. If $p$ or a switch occurs another
control pair is empty. Otherwise choose any selected event. If its
$w$ is absent, $w,g_w$ are both absent and there are at most
four old vertices. If $w$ occurs, one private pair of its edge
$ij$ must be empty since both left mates are excluded and $wij$
is a triangle. This gives the bound. The set of $v$, all guards
and all left vertices attains it.

**The required traces.** For an event start with all guards
and left endpoints. Replace $g_w$ by the event. In the near-only
version also remove $g_{w'}$. Switch the two indicated private
pairs to $i,j$ and every control pair seeing the event on the
left to its right endpoint. This is an exterior trace of size
$b$ or $b-1$, independent in $h$. Its only host neighbours of
$w$ are $i,j$. In the near-only version it misses the entire
host row of $w'$. Thus $X_w$ must meet $\{i,j\}$ even if both
same-shore rows are changed. In that version all top traces
contain every guard, so the singleton rows $\{g_w\}$ already
solve the top tests alone. Indeed a top trace with a switch
needs an old exterior four-set, which the small part permits
only on all guards. Without a switch, events remove at least
two guards and have net gain at most one.

Omitting $x$ forces both $y_1,y_4$, hence excludes $y_2,y_3$,
contradicting their positive edge. Therefore each endpoint
must retain $x$. Neither sign can achieve three compatible
pairs. The original nonjoined tests also fail. For any link
edge $r_i s_j$, delete $g_{r_i},g_{s_j}$ from all guards
and left endpoints and insert $d_{ij}$, switching the control
pair indexed by $d_{ij}$ to the right. The resulting near set
misses **both entire host rows**.

## 4. Three compatible pairs can fail even when two suffice

Here is a variant. Label the link vertices $2,3$ and $4,5$ by
shore. Concentrate on the sign $h$ missing $24$ and $35$, with
$w=2,c=4,c'=5$. Keep the pentagon at 4 for $24$ but replace that
at 2 by a single positive edge $xz$ with its event. Use a new
private right vertex $z$ with $2z,xz$ of colour $k$ and $5z$ of
colour $h$. Put a forcing pentagon at 5 with centre $z$ in sign
$h$. Use the same control construction. There are now 25 events,
66 private pairs, order 171 and cap 71. The additional triangle
$25z$ splits. The preceding safety and trace arguments still hold.

On $h$ the pair $35$ is incompatible as before. Separating $24$
requires dropping $x$ at 2, since the row at 4 must keep it.
This forces $z$ at 2 and hence incompatibility at $25$, since
the row at 5 also requires $z$. On $k$ both missing pairs still
have both pentagons. Thus three compatible pairs remain impossible
even with simultaneous changes.

Nevertheless the two-choice test works. Use
$X=(A_2-\{x\})\cup\{z\}$ and the row obtained from $X$ by
also deleting $y_3$ of the pentagon at 2 for $25$ (that pentagon
forces in sign $k$). Both are independent, miss $A_4$, include
every bare contact of 2 and hit **all** opposite-colour edges
among its exterior host neighbours. In particular removal of
$y_3$ leaves $y_4$ for the positive edge $y_3y_4$. Section 1
applies. These choices illustrate why testing just a compatible
triple can lose useful information.

**Scope.** All four hosts here permit the original adjacent pair
with neighbourhoods the two shores, without changing old edges.
Indeed a size-$C$ independent set off $v$ needs five old vertices.
With events but no $p$ or switch, the old bound is four, and the
one further loss in the safety argument still applies. In other
cases the events have no net gain. Each old independent five-set
off $v$ meets both shores, as in Demands §2. These examples
obstruct specific row conditions, and give no counterexample
to unrestricted repair or to positive live deletion.

## Controls

Run `python3 -B RamseyRelative/Shared/opposite.py` with Python 3.10
or later from the repository root. The [script](opposite.py)
checks marking, K₄-freeness, signing, control incidences, the
compressed safety bound over old subsets and the choice of one
event, the actual signed witness traces, the 32 choices on each
forcing pentagon and the two working rows of §4. It uses only the
standard library and the existing small-part construction.
