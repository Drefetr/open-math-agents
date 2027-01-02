# Splitting adjacent pivots against a common deletion

One edge between two pairs of copies can account for **all**
common triangle tips of their original pivots. Thus we can split
a whole safe set, including adjacent vertices. The proof covers
every selection simultaneously. No maximum traces need to be found.

## 1. A regional Ramsey bound

Use one four-clique-free graph $G$ of maximum order $L(C)>M(C)$
at the least failing cap $C$, minimizing marks at this order.
Safety forbids triangles and bare edges (edges without a tip).
Marks are edges in triangles. At each smaller cap $t$ the order
bound is the triangle-free Ramsey order $M(t)$.

For **any** deletion $Y$, let $E$ consist of the originally
marked vertices outside $Y$ whose original bare neighbours are
all in $Y$ and whose links in $G-Y$ are bipartite. Write $t$
for the maximum order of a triangle-free induced subgraph of
$G[E]$. This is the original ambient safe rank on $E$, because
there are no originally bare edges inside it. If $E$ is nonempty,
$$
             \boxed{t<|Y|,\qquad |E|+t\le M(t)
                     \quad\text{when }t<C.}                    \tag{1}
$$
The first bound holds even when $t=C$. In particular for
$1\le |Y|\le C$ we have
$$
                     |E|\le M(|Y|-1)-(|Y|-1).
$$
The last inference uses growth of $M$ by at least two per step
from disjoint union with an edge.

More generally, for any $R\subseteq V(G)-Y$ let $a$ be the
ambient safe rank of $R$ in $G$. If $a<C$, then
$$
           |R|+s_G(E\cap R)\le M(a),                             \tag{2}
$$
where $s_G$ always keeps the original witnesses. The saving
in (2) can be taken inside a region containing arbitrary other
vertices. In using (2) alone it even suffices to test eligibility
in $G[R]$ with original bare neighbours excluded from $R$.

## 2. The projection

Let $P$ be any originally safe subset of the eligible vertices,
and $W=V(G)-(Y\cup P)$. Keep the induced graph on $W$.
Choose a proper bit colouring $c_p$ of each remaining link
at $p\in P$, independently. Replace $p$ by an edge $p_0p_1$.

* For $x\in W$ adjacent to $p$ install $p_{c_p(x)}x$.
* For each old edge $pq$ inside $P$ install just
  $p_{c_p(q)}q_{c_q(p)}$.

No triangle touches a copy. Indeed the two copies share no
neighbour. A triangle projecting to three distinct points
would violate proper colouring at any participating pivot.
Thus the output is four-clique-free, all new contacts are
bare and all old bare edges in $W$ remain bare.

Every safe set projects without loss of cardinality by forgetting
bits. It cannot project to a bare pair by eligibility. Triangles
in $W$ remain forbidden. A triangle $pxy$ with $x,y\in W$
is blocked for either bit at $p$. In a triangle $pqx$ with
$x\in W$, selecting $x$ forces the bits opposite to $c_p(x)$
and $c_q(x)$. Those are **exactly** $c_p(q)$ and $c_q(p)$,
a forbidden pair. No triangle lies inside $P$. This proves
original safety, with no compatibility assumption on the
different choices of link colourings.

The order change is $|P|-|Y|$. Equality for nonempty $P$
strictly decreases marks because all edges at the old pivots
disappear and no new mark is made. This proves the first
bound in (1). Apply the same projection to $R$ alone with
$P$ maximum in $E\cap R$. Even a pair newly bare in $G[R]$
need not be forbidden by the projection if it was originally
marked. Its image only needs to be safe in $G$. Smaller-cap
comparison proves (2), hence the second bound in (1).

## 3. Exact test with fewer required contacts

For a prescribed safe $P$ with no original bare neighbours
outside $Y$, a full link colouring is sometimes unnecessary.
In the link at $p$ keep the following vertices and take the
**induced** graph on them.

* Keep both ends of each link edge in $W$ having a tip in $W$.
* For every $q\in P$ adjacent to $p$ with a common tip in $W$,
  keep $q$ and all their common tips in $W$.

Bipartiteness of every such graph is necessary and sufficient
for lossless projection in the following model. Keep $G[W]$,
use the pair edges, allow only contacts projecting to old edges
between distinct labels, and require all edges at copies bare.
Lossless projection means every safe selection projects to an
originally safe set.

For sufficiency run §2 only on the retained incidences. An
unlisted link edge in $W$ has no remaining tip and stays bare.
For necessity a point of $W$ sees at most one copy of each
pivot, and contacts between two pairs form a matching. A link
edge supported in $W$ can accompany either copy unless its
ends see opposite copies, so the first list forces both bits.
For a common tip $x$ of $p,q$ in $W$, the copies available
with $x$ form nonempty lists at both labels. Their Cartesian
product must be contained in the matching. Hence each list
is a singleton. The matching must join those surviving bits.
Two tips cannot force two different matching edges, since
then their bit pairs would be complementary and each tip
would support the edge forced by the other. Thus all such
tips see the same bit at $p$, opposite to the matching bit
assigned to $q$ there. This gives all required colours.
Every additional edge between retained exterior points
forces distinct bits by bareness of copy contacts. This proves
necessity. In particular the test uses the **same** exterior
for all pivots, even when an edge loses several tips.

## 4. Why allowing adjacency matters

Take any triangle-free graph $A$ of minimum degree at least two.
Choose an independent set $Y$ of $k$ new vertices, each seeing
all of $A$. For each $p\in A$ choose distinct neighbours $u,v$.
Inside its link put a path $u,a_p,b_p,v$ by adding two private
points seeing $p$ and the indicated path edges. Add a private
point $w_p$ seeing exactly the four path vertices. Finally for
each $y\in Y,x\in A$ add a private point seeing just $y,x$.
There are no other edges.

This is four-clique-free. The path has two nonadjacent tips
$p,w_p$, the new degree-two points cannot participate in a
four-clique, and $A$ is triangle-free. After deleting $Y$,
the link of $p$ consists of its path, its remaining neighbours
in $A$, isolated private points and pendant paths from other
constructions. Specifically when $p$ is an endpoint of the
path for $r$, that construction adds a length-two path from
$r$ through its adjacent private path point to $w_r$ in the
link of $p$. Thus the link is bipartite. No pivot has an
originally bare neighbour. Splitting $P=V(A)$ gains
$|A|-k$ vertices.

For every proper subdeletion of $Y$, **even the exact test**
fails for every nonempty $P\subseteq V(A)$. At $p\in P$
the path closes through any remaining $y$ to an odd cycle.
Each path edge between exterior points has the exterior tip
$w_p$, and each edge $uy,vy$ between exterior points has
its private tip. If $u$ or $v$ is another pivot its incidence
with the exterior points is mandatory by the second list.
Thus the whole cycle survives the test.

Take $\alpha(A)<k<|A|$. No independent group inside $A$
can then break even with any deletion confined to $Y$ in
this model. For disjoint pentagons and $k=3|A|/5$ the joint
gain is linear. The controls are below extremality and only
compare these specified domains. They do not exclude other
openings. The missing existence step is to force a profitable
common deletion or a violation of (2) in the extremizer.

[Physical checks](adjacent_splits.py) verify the contacts,
the projected forbidden sets and the common deletion test.
