# What two blocked sides force

An old triangle-free graph $H$ on $F$ is **blocked** at cap $C$ if
$\alpha(H)\le C$ but adding one vertex, with arbitrary neighbourhood
and all old edges fixed, cannot preserve both conditions. Equivalently

$$
 \text{for every independent } A\subseteq F \text{ there exists an
 independent } S\subseteq F\setminus A \text{ of size } C.       \tag{1}
$$

Indeed $A$ is precisely a candidate new neighbourhood. In particular
$\alpha(H)=C$, and taking $A$ of size $C$ shows $|F|\ge2C$.
Nothing here restricts $A$ to the deleted vertex's original link.

## 1. A decomposition for one blocked graph

Every independent $A$ satisfies $|N_H(A)|\ge |A|$.
For any maximum $S$ disjoint from $A$, replacing $S\cap N_H(A)$ by
$A$ proves $|S\cap N_H(A)|\ge|A|$.

**Equality forces a union of isolated balanced complete bipartite
components on $A\cup N_H(A)$.** In fact let $B=N_H(A)$ and
$X=F\setminus(A\cup B)$. A maximum missing $A$ contains all of $B$, so
$B$ is independent. The preceding expansion on subsets of $A$ gives
a perfect matching from $A$ to $B$ by Hall's theorem. Hence
$C=|A|+\alpha(H[X])$, since the matching gives the upper bound and
$A$ has no neighbours in $X$. Every maximum takes exactly one endpoint
of each matched pair and a maximum in $X$.

If $z\in X$, the set $A\cup N_{H[X]}(z)$ is independent by
triangle-freeness. A maximum missing it contains $B$, and its part
in $X$ contains $z$ by maximality. This excludes all edges from $z$
to $B$. Within $A\cup B$, a maximum takes $|A|$ vertices and its
complement there takes $|A|$ too. That complement must be independent.
Indeed apply (1) to the maximum and use the matching count on the
disjoint maximum. Thus any independent pair in one connected component
of $H[A\cup B]$ lies in a single bipartition class, by applying (1)
to that pair. Every opposite pair in a connected component is therefore
adjacent. The matching balances each component.

Conversely, one shore of an isolated $K_{m,m}$ has neighbourhood of
the same size. Removing all such components gives the remaining graph
$R(H)$. All its nonempty independent sets satisfy strict expansion.
Every connected component $P$ of $R(H)$ has minimum degree at least two
and $|P|\ge 2\alpha(P)+1$ by taking a maximum set in $P$. Property
(1) holds separately in each component at its own independence number
because independence is additive on disjoint unions. In particular
$R(H)$ has at most $|F|-2C$ components. At $|F|=2C$ the entire graph
is a union of balanced complete bipartite graphs.

## 2. Consequences of blocking both sides on the same remainder

Let $G$ be K₄-free of safe cap $C$, with deleted set $D$ and remainder
$F$. Take a good colouring of the ambient marked graph restricted to
$F$. Write $H_0,H_1$ for its two triangle-free sides. Their union
is $G[F]$ and their intersection is the set of ambient bare edges
in $F$. Every independent set of either side is ambient-safe. Assume
both are blocked.

**Every triangle in $F$ contains an edge in one of $R(H_0),R(H_1)$.**
Suppose otherwise. After exchanging sides if necessary, the two edges
$xz,yz$ of a triangle belong to one balanced complete bipartite
component $A:B$ in $H_0$, with $x,y\in A$. The third edge $xy$ belongs
to a balanced complete bipartite component $U:V$ in $H_1$. The set
$B$ contains no host edge, as that would give a K₄ with $x,y$.
Likewise at least one of $U,V$ contains no host edge. Name that shore
$V$ and label $y\in V$, $x\in U$. No $b\in B$ lies in $V$, since
$xb$ would be common to the sides and hence bare, despite the
triangle $xyb$.

By (1), an $H_0$-maximum $S$ avoids $V$. Since it omits $y$, it uses
the whole shore $B$ and none of $A$. In particular $x\notin S$.
The vertex $x$ has no $H_1$-neighbour in $S$. Its host neighbours in
$S$ are exactly $B$, an independent set, and every $xb$ is marked
via $y$. Thus $S\cup\{x\}$ is ambient-safe of size $C+1$, impossible.

This shows that at least **two** vertices of every surviving triangle
belong to the union of the two remaining graphs. For a connected component
$P$ of $G[F]$ avoiding both remaining graphs, both sides restrict to
unions of balanced complete bipartite graphs, and $G[P]$ is triangle-free.
Let $Q$ be its ambient bare edges. Any $Q$-independent subset is
ambient-safe in $P$, and can be combined with a maximum of $H_0$
on $F\setminus P$. Thus $\alpha(Q)=|P|/2$. Since $Q$ is bipartite,
it has a perfect matching. Directly, for a subset of one shore with
too few neighbours, take that subset and the non-neighbours in the
opposite shore to contradict $\alpha(Q)=|P|/2$.

### One deletion

If $D=\{v\}$, every such $P$ consists only of bare edges. To see
this, suppose $xy$ belongs to just $H_0$ in $P$. The only possible
triangle on $xy$ uses $v$. In the bare perfect matching write
$x',y'$ for the mates of $x,y$. Neither mate can neighbour $v$,
and $x'y'$ is an $H_0$ edge by completeness of its block. Thus
$x'y'$ is bare as well. The path $x,x',y',y$ now forces $xy$ to
belong to the same complete bipartite block of $H_1$, a contradiction.
The other side is symmetric.

**If $|F|\le 2C$, at least one of the two sides extends with all old
edges fixed.** In a simultaneous failure equality must hold. Both
remaining graphs are then empty, so every edge in $G[F]$ is bare.
No triangle can use $v$ either, since it would contain a marked edge
in $F$. Thus $G$ is itself triangle-free with independence at most $C$
and extends both sides. This is a statement about designated terminal
sides, even though comparisons of this small order are easy by other
constructions.

### Any number of deletions

The replacement operation in [Gluing](../Gluing.md) gives quantitative
information for debt $d=k+1$. Put $b=\sum m$ over all balanced
$K_{m,m}$ components of a blocked side $H$. If $b>0$, replace their
$2b$ vertices by a cap-$b$ triangle-free graph of order $3b-1$, obtained
by repeated one-pair gluing of edges. When $R(H)$ is nonempty, glue this
to $R(H)$ with one more pair. The resulting independent cap is $C$,
the order gain is $b$, and restriction can remove any overshoot. With
empty $R(H)$ the guaranteed gain is $b-1$. This operation allows changing
old edges. If $b=0$ no replacement is needed.

Consequently, in any simultaneous blockage that survives these repairs
and has both $R(H_i)$ nonempty, each side has at most $2(d-1)$ vertices
outside its remaining graph. Moreover, if $R(H)$ has $p>0$ connected
components, each has at least two vertices. A path on those components
and, when $b>0$, the cap-$b$ replacement, can use distinct anchors at
each incident edge. [Block gluing](../Gluing.md) therefore gives the
larger guaranteed gain $b+p-1$, including the case $b=0$.
A necessary condition for this repair to fail is $b+p\le d$.
For $d=1$ the only unrepaired blocked side is connected and strictly
expanding, apart from the single-edge case. The latter cannot be the
whole of both blocked sides in a valid one-deletion host.

If a side does extend, the decomposition may instead be applied to the
first graph where further fixed extension stops, with the remaining debt.
The coupled triangle argument requires the original two host sides and
does not automatically persist after rewiring.

## 3. A local trace test when one deletion destroys all triangles

If $D=\{v\}$ and $G[F]$ is triangle-free, let $Q$ be the ambient
bare graph on $F$. Then $\alpha(Q)\le C$. If $H_i$ is blocked, every
marked $H_i$ edge $xy$ in $F$ needs a bare path of length three between
its ends. Indeed $x,y$ neighbour $v$, and their $Q$-neighbours lie
outside $N_G(v)$. All host edges between those neighbours are therefore
bare. If the path were absent, $N_Q(x)\cup N_Q(y)$ would be independent
in $H_i$. A maximum missing it by (1) must contain both $x,y$, since it
is also a maximum of $Q$. This contradicts $xy\in H_i$. The argument
actually exhibits an extending neighbourhood whenever the path is absent.

For arbitrary $|F|$, a single deletion destroying all triangles always
allows restoration after adding the remaining host edges, since $G[F]$
is triangle-free. Join $v$ only to its bare neighbours. They are independent
in the host and every independent set of the resulting graph is safe.
The bare-path test concerns the stricter problem with old edges fixed.

## 4. Critical edges and a degree filter after old-edge deletions

There are two different uses of edge criticality. Call an edge critical
if erasing it increases the independence number. Assume the original
terminal side $H_i$ has independence number $C$. For a marked critical
edge $xy$ of $H_i$ there is an independent set $S$ of size $C+1$ after
its erasure. Necessarily $x,y\in S$, and $S$ has no ambient bare edge
because all bare edges are retained. The host cap forces a triangle in
$S$. Every such triangle uses $xy$, since it must have at least one
edge in $H_i$ by goodness of the colouring. Its two other edges lie in
the opposite colour. In particular $xy$ cannot simply be added to the
opposite terminal graph while retaining triangle-freeness. Equivalently
if a marked edge can be added there, it can also be removed from this
side without losing the cap. This statement concerns the **original**
signing. After earlier erasures new independent sets may not be safe.

For a separate test allow old-edge deletions preserving the cap and
ask for **one** additional vertex. Suppose the original side has
independence $C$ and cannot be enlarged even by the following operations.
Take a spanning subgraph $H$ minimal under edge deletion subject to
$\alpha(H)\le C$. Try either a fixed extension of $H$ or gluing two
nonempty components. Then $H$ must be blocked, connected, and all its
edges critical. If $|F|>2C$, the decomposition above gives strict
expansion for every nonempty independent set in $H$. Necessarily

$$
                 \Delta(H)\le |F|-2C+1.                    \tag{2}
$$

Here is a direct proof. In any graph with independence $a$, if the
intersection of all maximum sets is empty then its order is at least
$2a$. Indeed, for an accumulating family of maxima, write $I,U$ for
their intersection and union. Adding another maximum $S$ gains
$|S\setminus U|$ in the union and loses $|I\setminus S|$ in the
intersection. The gain is at least the loss because $(S\cap U)\cup I$
is independent. Every member of $U$ belongs to a previous maximum
containing $I$. Thus $|I|+|U|$ never drops below its initial value $2a$.

Fix $x\in F$, put $T=H-N_H[x]$, and let $K$ be the intersection of
the maxima of $T$. For each neighbour $y$ of $x$, criticality supplies
an independent $(C+1)$-set after erasing $xy$. Removing $x,y$ leaves
$C-1$ vertices in $T$ avoiding $N_H(y)$. Since any independent set
in $T$ can be enlarged by $x$, this proves $\alpha(T)=C-1$, and
$K$ has no neighbour outside $T$. If $K$ is nonempty, then
$|N_T(K)|>|K|$ by strict expansion. The graph $T-N_T[K]$ has
independence $C-1-|K|$ and empty intersection of its maxima, by the
definition of $K$. Consequently

$$
 2(C-1)\le |T|+|K|-|N_T(K)|\le |T|=|F|-1-\deg_H(x).
$$

This also holds for empty $K$ and proves (2). In particular, if
$|F|=2C+1$ then minimum degree at least two forces a single odd cycle.
For $C\ge4$ the vertices $0,3,6$ in cyclic order form an independent
neighbourhood for the new vertex. Removing them leaves three paths of
even orders $2,2,2C-6$, of combined independence $C-1$. Thus at this
size and $C\ge4$ **every** side admits a one-step repair by the allowed
operations. The argument for (2) uses only triangle-free cap
preservation after erasure, without any claim about host safety.

## Scope and controls

Run `python3 -B RamseyRelative/Traces/blocker.py` from the repository
root. It checks the equality decomposition on small triangle-free graphs
and all pairs of blocked sides on one through six old vertices, including
all possible single new neighbourhoods satisfying the host hypotheses.
An additional example tests that a blocked side can be connected and
strictly expanding. These checks complement the proofs. No assertion
here eliminates every pair of connected, strictly expanding blocked sides
at larger orders.
