# Reusing terminals at unchanged cap

The [one-anchor operation](AnchorFibres.md) allows many separated
labels to use one partner. Here **both shores can reuse partners**.
The gain is one point per edge of a four-cycle-free bipartite graph,
without any spare rank. Order matters even on six terminals.

## 1. The construction

Let $H$ be four-clique-free. Write $s(H)$ for the largest size
of a selection avoiding triangles and bare edges (edges in no
triangle), and $g_H(x)$ for the number of edges at $x$ in triangles.
Use intrinsic status in each graph.

Choose disjoint sets $A,B$ whose union is independent in $H$.
Let $F$ be a simple bipartite graph between them with no four-cycle.
Use these sufficient conditions for distances measured in $H$.

* The ends of every edge of $F$ have distance at least four.
* The ends of every simple path of length two or three in $F$
  have distance at least three.

In particular if the terminals are pairwise at distance at least
three, only the first test remains. Distances between different
components are infinite.

**Theorem.** There is a four-clique-free output $J$ satisfying
$$
 s(J)\le s(H),\qquad |J|=|H|+|E(F)|,\qquad
 m(J)-m(H)=\sum_{x\in A\cup B}d_F(x)g_H(x),                 \tag{1}
$$
where $m$ counts edges belonging to triangles.

Process the left vertices in any order, finishing all edges at
each before starting the next. For each $xy$, $x\in A$, $y\in B$,
use [distance gluing](DistanceRecovery.md) in the **current**
graph. Add $xy$ and a new $z_{xy}$ adjacent to the union of the
two open neighbourhoods immediately before this step.

At distance at least four these neighbourhoods are disjoint and
anticomplete. The edge $xy$ is bare. The only added triangles
copy triangles at either endpoint onto the new point, since no
endpoint belongs to the union. No old bare edge changes status,
and each link is triangle-free. A safe selection using the new
point misses at least one endpoint. Replace it by that endpoint,
whose bare contacts and triangle blockers were copied. This proves
rank control at each legal step. All new contacts at terminals
are bare since no original triangle uses two terminals and this
property persists under copying. Thus every step costs exactly
$g_H(x)+g_H(y)$ marks.

### Why the next edge stays legal

Before processing $xy$, no earlier new point is adjacent to $x$.
Indeed a point created at $ab$ sees a terminal precisely if it
was a neighbour of $a$ or $b$ at creation. The only contacts
between terminals are previously processed edges of $F$. For
$x$ to be such a neighbour would need $xb$ before $ab$, which
is impossible before the start of the star at $x$, and impossible
within that star since $a=x$ then. Old point-to-terminal contacts
of a created point never change.

Thus the first step from $x$ goes to an old nonterminal or an
earlier right neighbour $r$. A path of length at most three to
$y$ using no created point is impossible. With no installed edge
it violates the first test. With one installed edge the remaining
two steps would join ends of a two-edge path of $F$ via $H$,
violating the second test. Two installed edges and one old edge
would require an old edge between terminals. A path entirely
in installed edges would close a four-cycle or violate bipartiteness
or simplicity.

The only remaining short path is $x,w,z_{ab},y$. Here $ay$ was
installed before $ab$, so $a\ne x$ and $b\ne y$. If $w$ is a
terminal then $xw,aw,ay,xy$ form a four-cycle. Otherwise $w$
is an old common neighbour of $x$ and one of $a,b$. The paths
$xya$ and $xyab$ exclude these possibilities. This proves (1).

**Order control.** On six isolated terminals propose the edges
of a six-cycle in cyclic order $0,1,\ldots,5,0$. Doing $01,23,45$
and then $12,34$ leaves $5,z_{34},z_{12},0$ as a short path.
The final step fails. Finishing the stars at $0,2,4$ succeeds.
A four-cycle itself cannot be completed in any order by this
operation since its first three edges already give a short path.
Consequently on a separated bipartite candidate graph the largest
four-cycle-free subgraph gives the **exact** maximum number of
these sequential operations restricted to candidate edges.
Here separated means mutual distances at least three and all
candidate edges at distance at least four.

## 2. A direct order price

Let $L(c)$ be maximum four-clique-free order at safe rank at most
$c$, and $M(c)$ maximum triangle-free order at independence at
most $c$. For $s(H)\le c$ put $k=L(c)-|H|$. Necessarily
$$
                         |E(F)|\le k.                           \tag{2}
$$
In a least failure at $C$ use $L(c)=M(c)$ for $c<C$. Thus for
$H=G-X$ in an order-$n$ counterexample, if $s(H)\le c<C$,
$$
                  |X|\ge n-M(c)+|E(F)|.                         \tag{3}
$$
At $c=C$ and $n=L(C)$ this becomes $|X|\ge |E(F)|$. If marks
are minimized at that maximum order, equality also requires the
sum in (1) to be at least $m(G)-m(H)$. In particular a nonempty
loss of marks and exclusively unmarked terminals prohibit equality.
No equality between maximum order and $M(C)+1$ is used.

### A quadratic incidence construction

For any power of two $q\ge2$, over the field of size $q$ take
$q^2$ points $(u,v)$ and $q^2$ lines $(a,b)$, joining them when
$v=au+b$. Two points share at most one line, and there are
$q^3$ incidences. Thus $2q^2$ mutually distance-four-or-more
terminals pay for $q^3$ extra points at unchanged cap.
This scale is sharp for a single bipartite proposal on these
terminals up to constants. With shore sizes $a,b$ and $m$ edges,
counting right pairs at left vertices gives
$m^2/a-m\le b(b-1)$ by Cauchy-Schwarz when $a>0$.

For any set of $p\ge8$ terminals at pairwise distance at least
three let $f$ count unordered pairs at distance at least four.
Take the largest power of two with $2q^2\le p$. Randomly inject
the point and line vertices into the terminals and keep just
the incidences at distance at least four. Every outcome satisfies
(1). Hence
$$
        k\ge q^3 f/\binom p2,\qquad
        f\le k\binom p2/q^3=O(k\sqrt p).                         \tag{4}
$$
In particular after any $k$ deletions from a maximum-order graph,
a set with mutual distances at least four **in the remainder**
has size less than $8k^{2/3}$ for $k\ge1$ (use $p<8q^2$
when $p\ge8$). At $k=0$ there is no far pair.
For a separated set with $k=o(p^{3/2})$, almost all pairs have
distance exactly three, with an actual edge between their
disjoint neighbourhoods. The same estimate applies to the
slack of any smaller-cap remainder.

Taking a maximal set of mutually distance-at-least-four vertices
gives a cover of the remainder by fewer than $8k^{2/3}$ balls of
radius three for $k\ge1$. In particular the number of components
is below this bound. Each component has diameter less than
$32k^{2/3}$, by taking every fourth vertex of a geodesic.
The exponent in this last application is only an upper bound.

### A common deletion before processing

There is also a test without separated terminals initially.
Fix independent terminals in $H$ and any four-cycle-free
bipartite proposal. List the interiors of all simple $H$-paths
of length two or three between proposed partners, and of length
two between ends of two- or three-edge proposal paths.
Every interior is outside the terminals by independence.
This list consists only of singletons and pairs. Any cover $Y$
of it enables (1) in $H-Y$, as intrinsic safety there implies
safety in $H$. Consequently
$$
                      |E(F)|-\tau(\text{list})\le k.             \tag{5}
$$
All shared interiors are paid once. In particular, for $p=2q^2$
independent terminals without an initial separation hypothesis,
delete all nonterminals seeing at least two terminals, say $h$
vertices. Count $f$ again after this deletion. Then
$h+k\ge q^3 f/\binom p2$. This trades a physical deletion
directly against the same order gain.

## 3. A control and the limit

Attach a private triangle to each of $2q^2$ otherwise isolated
terminals, using two fresh vertices per triangle. The construction
still gains $q^3$ at unchanged cap, even though all terminals are
marked. A matching on the prescribed terminals could use at most
$q^2$ edges. These disconnected hosts are below failure order.
The gain is a real graph construction, and does not show that
such terminals exist at a profitable deletion in a first failure.

The remaining obstruction is concentration. A small deletion
can leave most terminal pairs at distance three, or leave so
many common neighbours that the two- and three-edge tests cost
the entire gain. The argument does not force a cheap cover in
(5) in that regime.

[Checks](star_order.py) recompute ranks and marks on small hosts,
test the failing six-cycle order, and check the incidence construction.
