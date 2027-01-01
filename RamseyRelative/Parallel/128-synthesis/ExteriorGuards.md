# When all contact tests pass together

The traces in [DirectedRows](DirectedRows.md) **can coexist**.
There are diameter-three graphs on which every replacement of
the pivots by more sites fails if the sites only see the old
contacts and one another. The sites need not form a triangle-free
graph and the replacement can change the status of old edges.

Allowing one site to reach beyond the contacts gains a vertex
on the same family. At maximum order this forces a short path
whose interior participates in a prescribed exchange. The
distinction is between paths in the graph and paths supported
by the particular maximum.

## 1. An exterior test at a unique path

Use intrinsic safety, excluding bare edges and triangles in a
four-clique-free graph $H$ of rank $c$. A vertex is unmarked if
it is in no triangle. Let $r,j$ be unmarked at distance three
with just one three-edge path
$$
                         r,b,a,j .
$$
Take any independent set $X$ outside $\{r,j\}\cup N(r)\cup N(j)$
anticomplete to $N(r)$. In the output

* add $rj$ and all edges from $r$ to $X$,
* add one point $z$ on $N(r)\cup(N(j)-\{a\})$.

All displayed neighbourhoods are original. All additions are
bare. Indeed the row is independent by uniqueness of the path,
the new neighbours of $r$ together with its old ones are
independent, and $z$ does not see $r$ or $j$. No old status
changes.

**Exact criterion.** Rank increases if and only if there is a
maximum $T$ in $H$ with
$$
        r,a\in T,\qquad j\notin T,\qquad
        T\cap (X\cup (N(j)-\{a\}))=\varnothing.                   \tag{1}
$$
In that case $T-a+j$ is another maximum. Indeed an excess must
use $z$ with an old maximum. It must contain $r$ since otherwise
$r$ could be added in $H$. This excludes $j$ and $X$. Maximality
requires $a$ to block $j$. Conversely $T+z$ works. Thus if (1)
fails the output gains one vertex at cap $c$.

This applies at any maximum order $L(c)$ and in particular at
$M(c)$ below a least failing cap. In a full-order host (1) must
hold for **every** admissible $X$, with $T$ allowed to vary.

### Supported paths for competitors

Let $U\subseteq N(j)-\{a\}$ consist of unmarked vertices and
write $D=N_H(U)-\{j\}$. The set $D$ misses $N(j)$ by independence
and misses $N(r)$ by uniqueness of the path. It misses $r$ too.
For any independent
$$
                     X\subseteq D-N_H(N(r))
$$
take the maximum in (1). There is a matching from all of $U$
into $T\cap (D-X)$. Indeed for any $U'\subseteq U$ remove its
selected neighbours and insert $U'$ together. Unmarkedness and
independence make this safe, giving Hall's inequalities. In
particular with $F=H[D-N_H(N(r))]$ one can force at least
$$
                   |U|-\operatorname{vc}(F)                       \tag{2}
$$
distinct matched points $w$ seeing $N(r)$ by taking $X$ a
maximum independent set of $F$. Each supplies a path $p,w,q,r$
for its matched $p$, with $w$ in this same $T$ and $q\in N(r)$.
No distinctness of $q$ is claimed. The vertices on the paths
are distinct by the neighbourhood conditions above.

For a single competitor $p$, $F$ is edgeless. Hence some
three-edge path from $p$ to $r$ has its first interior point
in a maximum supporting the swap $a\leftrightarrow j$ through
$r$. Diameter three alone does not give this. Even if many
such paths exist they can all use points absent from every
maximum, as below.

## 2. A barrier for every replacement confined to contacts

Take $t\ge4$ independent pivots indexed by $P$. Their only
neighbours are contacts $x_{ij}$ for $j\ne i$ at pivot $i$.
On the contacts the only edges are $x_{ij}x_{ji}$. Denote the
remaining vertices by $W$. Suppose the host is triangle-free
and for **every** choice of at most one contact per pivot with
no opposite pair there is an independent set of size $c-t$
in $W$ avoiding the neighbours of those chosen contacts.

Delete $P$, keep the rest induced and add more than $t$ sites
with arbitrary edges to contacts and among themselves. Assume
the output is four-clique-free. Its rank is at least $c+1$.

**Proof.** For a site $s$ draw the arc $i\to j$ whenever
$s x_{ij}$ is **not bare in the output**, including absence.
Every pair has at least one arc, since if $s$ sees both
opposite contacts they form a triangle with it.
Take a sink strongly connected component $K$. Every vertex
outside it sends an arc into every vertex of $K$.

If $|K|\ge3$, it contains a directed simple cycle of length at
least three. Otherwise each internal arc must have a reverse
by taking a shortest return path, and any three vertices give
a cycle. Select one outgoing arc at every vertex by following
the cycle or reducing distance to it. Their contacts are
distinct, with no opposite pair, and none is bare-adjacent
to $s$. They and $s$ together with the promised
set in $W$ are safe of size $c+1$. There is no triangle
because the chosen old vertices are independent.

Otherwise assign the site any index $j\in K$. Every other
index sends an arc to $j$, including the other member if
$|K|=2$. Some $j$ is assigned twice. Write $s,s'$ for the two
sites. The $t-1$ contacts $x_{ij}$ into $j$ avoid bare edges
to either. If $s,s'$ are nonadjacent these contacts, the two
sites and the promised set in $W$ finish the proof.

For $t\ge4$ these sites are necessarily nonadjacent. Their two
sink components together use at most three indices since they
share $j$. Choose $l$ outside both. Both sites see $x_{jl}$
by bare edges, as there is no outgoing arc from either sink
to $l$. Adjacency would contradict bareness.

## 3. Simultaneous realization at diameter three

For any $t\ge4$ start with exactly the pivots and contacts
of §2. For each pivot put its $t-1$ contacts at the leaves
of a full binary tree. The trees are only instructions.
For each internal node put a disjoint edge of two switches
in $W$. Join one end to all contacts in the left child and
the other to all in the right child. The base is triangle-free.
Write $d=t(t-2)$ for the number of switch edges.

For $s>0$ selected contacts at one pivot, exactly $s-1$
nodes have selections in both children. This follows by
contracting unary nodes in the subtree leading to the selected
leaves. These nodes forbid both switches, so the contribution
from that pivot, its contacts and switches is at most
$(t-2)+1$, also true at $s=0$. Taking all pivots and one
switch per edge attains the base rank $d+t$. For any compatible
partial choice in §2, one switch per edge remains available.

To enforce diameter three let $V_0$ be the contacts and switches.
For every nonadjacent pair in $V_0$ add an independent hub
adjacent to that pair. For each pivot group unrepresented in
the pair, also join this hub to one switch of that group.
These extras do not meet any edge inside the row. Join all
$h$ hubs completely to an independent bank of $h+1$ fresh
vertices. One may enlarge hub rows to arbitrary independent
sets of $V_0$ and keep any subfamily covering every nonedge
pair there, taking $h$ and the bank size after this change.
There are no further edges. The graph remains
triangle-free. Its rank is
$$
                      c=d+t+h+1 .
$$
Indeed using any hub loses the bank, so every maximum uses
the entire bank and no hub. The bank and one switch per edge
give the sets of size $c-t$ required in §2. All functional
choices and all incoming stars of contacts are realized in
the **same** graph. In particular this meets all the tournament
and rooted trace demands of [DirectedRows](DirectedRows.md).

Each hub reaches every pivot in at most three steps via its
representative in that group, since a switch touches at least
one contact. Every pair in $V_0$ has distance at most two,
so every pivot reaches $V_0$ within three. The bank connects
the hubs in two steps, reaches $V_0$ in two and reaches each
pivot in three. Every hub reaches $V_0$ in at most three via
the bank. Pivots have mutual distance exactly three as before.

## 4. Escaping the barrier

Take distinct $r,j,k$ and use §1 with $a=x_{jr}$ and
$p=x_{jk}$. The only neighbours of $p$ other than $j$ are
$x_{kj}$, some switches at $j$, and hubs. No listed nonhub
sees $N(r)$. Thus every path in the single-competitor
conclusion of §1 must use a hub as its first interior point.
No maximum contains one. Equivalently take $X$ to be the
listed nonhubs. The graph in §1 gains a vertex at unchanged
cap. Its rank is still $c$. Use one contact
per pivot along a directed cycle of length $t$, the bank
and compatible switches. None of the new edges lie inside
this set. Only the new contacts to switches go beyond the
domain of §2.

This is not an example at Ramsey order. The order is
$t^2+2d+2h+1=O(c)$, below $M(c)$ for large $t$ by the
[Ramsey growth bound](RankLoss.md). The bank also has an
obvious cheap closed neighbourhood. The control isolates
what the simultaneous trace test and diameter alone miss.
In a first failure we still have to rule out actual paths
paid for by the selected points in (2), or exploit them
elsewhere. No universal descent follows here.

[Checks](exterior_guards.py) verify the graph construction,
the exterior escape and the obstruction decoder.
