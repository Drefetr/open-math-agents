# Returning to the two actual terminal sides

The preceding reductions work on an abstract triangle-free graph.
Here the fact that the two signs belong to the **same** K₄-free
capped host gives additional restrictions. Use the actual sides before
arbitrary edge deletions. A good recolouring is allowed. A side after
independent critical trimming does not automatically qualify.

Write $G$ for the host of safe cap $C\ge4$, $F$ for a colourable
restriction of order $N$, $H_0,H_1$ for the sides. Both keep all ambient
bare edges, each keeps one colour of ambient marked edges and every
independent set of either is ambient-safe. Assume there is no
triangle-free comparison at cap $C$ of order $N+1$. This is the
one-deletion obstruction when $|V(G)\setminus F|=1$. The results also
apply to an intermediate one-step failure with the stated safety data.
The relevant order has $N>2C$, since $M_3(C)\ge3C-1$ by edge gluing.

## 1. The three-vertex deletion rule

For **any** triangle-free graph $T$ of order $N-3$ and cap $b=C-1$,
we have $\alpha(T)=b$ and each vertex has a unique possible
neighbourhood given the graph on the others. This follows from
[Critical §2](Critical.md). A strict cap saving gives two disjoint
edges, and a second possible neighbourhood gives a four-cycle repair,
both of order $N+1$. Such a $T$ also has minimum degree at least three.
Otherwise remove one more closed neighbourhood from $T$ and use the
cap-two merge in [Credit](Credit.md).

Fix $v\in F$. Let $U,W$ be respectively the bare and marked neighbours
of $v$ **in $F$**, put $u=|U|$, and let $L=G[W]$. Each edge of $L$
is marked and $L$ is triangle-free by K₄-freeness. If $S\subseteq W$
retains no edge of colour $1-i$, put
$$
                   P(S)=(F\setminus N_G[v])\cup S.
$$
Then $\alpha(H_i[P(S)])\le b$. Indeed each side-independent set
there extends safely by $v$. It avoids $U$ and contains no $L$ edge.
Consequently
$$
                u+|W|-|S|\ \ge\ 2.                             \tag{1}
$$
Otherwise the comparison at cap $b$ already has order at least $N-2$
and adding three vertices with an edge merge suffices.

At equality the three-vertex deletion rule applies. In particular
suppose $S'$ is obtained from $S$ by exchanging $z\in S$ for
$w\in W\setminus S$, and still retains no edge of colour $1-i$.
The following is then forced.

* The side-$i$ neighbourhoods of $z,w$ in $P(S)\setminus\{z\}$
  are identical, by applying uniqueness to the two completions.
* If $wz$ has colour $i$, these common neighbourhoods must be empty
  by triangle-freeness, contradicting the minimum degree. Even if
  $wz$ is absent or has the other colour, any retained edge of
  colour $i$ from $w$ into $S\setminus\{z\}$ is impossible when
  $S$ is independent in $L$, since $z$ did not have that edge.

In particular, at an actual degree-two vertex of $H_i$, take $S$
to be the neighbours joined to $v$ only in the opposite colour.
This satisfies equality by triangle-freeness of the opposite side.
Every marked side-$i$ neighbour $w$ of $v$ must see at least one
vertex of $S$ in the opposite colour, by (1) on $S\cup\{w\}$.
If it sees just one, say $z$, the identical-neighbourhood conclusion
above holds. This tests each spoke against the other terminal sign.

## 2. An equality restriction on the whole link

Let $S$ be maximum independent in $L$, so (1) holds for **both**
signs. Suppose equality holds. Then every $w\in W\setminus S$ has
at least **two neighbours of each colour** in $S$.

Indeed $w$ has a neighbour in $S$ by maximality. If all edges from
$w$ to $S$ have the same colour $i$, adding $w$ on side $i$ violates
(1). If just one has colour $1-i$, erase its endpoint $z$ and insert
$w$. A retained colour-$i$ edge to another member of $S$ now contradicts
the exchange rule. This proves the claim, including small $|S|$.

**Corollary.** If $v$ has degree two on **both** sides, both of its
incident edges in $G[F]$ are bare. There are no other old neighbours.

Indeed $|W|=4-2u$. If $u=0$, the triangle-free graph on four marked
neighbours has independence at least two. If $u=1$, the two marked
neighbours have independence at least one. In each case (1) forces
equality with $|S|=2-u$ and $W\setminus S\ne\varnothing$, impossible
by the preceding result. Thus $u=2$.

This proof only uses explicit repairs. It does not assume any
unproved lower bound on a consecutive Ramsey difference.

## 3. Exclusion in a completed first failure

Now suppose $V(G)=F\cup\{r\}$ at a first failing cap and restrict to
$n=M_3(C)+1$, as in the [parent induction](../README.md). If a vertex
$v$ has degree two on both sides, its two old edges are bare. If
$vr$ is present it too is bare, since a triangle through it would
use an old incident edge. If $vr$ is absent, $v$ has degree two
in the whole host. Deleting its closed neighbourhood leaves induced
safe cap at most $C-1$, because every safe set there extends by $v$.
Smaller-cap induction and the edge merge then recover the whole order.
Hence the only possibility is a pure bare vertex of degree three,
adjacent to $r$. There can be at most one such vertex. A pair would
have to be adjacent by [Credit](Credit.md), contradicting bareness
since both see $r$.

In fact one can always choose a completed host. Repeatedly add an
edge between nonadjacent vertices with no common neighbour. This adds
a bare edge, creates no triangle, preserves the entire marked graph
and never increases the safety cap. The procedure terminates with
every pair at distance at most two. It preserves colourability on each
restriction. If paid choices are needed they must be taken anew on
the completed host, since bare counts can change.

Every host neighbourhood is safe by K₄-freeness, so the maximum degree
is at most $C$. In the completion a degree-three vertex implies
$n\le1+3+3(C-1)=1+3C$. But $M_3(4)\ge13$ by the circulant in
[Credit](Credit.md), and merging edges gives $M_3(C)\ge 3C+1$
for $C\ge4$. This contradiction excludes the degree-three vertex.
Thus **the two degree-two sets are disjoint in a completed one-deletion
first failure**. This is a condition on the actual signs. It is not
asserted for two unrelated critical reductions.

## 4. A marked adjacent pair on one actual side

There is also a stronger restriction on the remaining path of
[Critical §3](Critical.md) when its middle edge is marked. Suppose
$x,p,q,y$ is such a path on the red side, with $p,q$ of degree two.
Write $U'=F\setminus\{x,p,q,y\}$, let $B$ be the common external
red neighbourhood of $x,y$, and put $T=H_0[U'\cup\{y\}]$.
In this section sets of neighbours without a colour qualifier are
taken in the original host. As above $T$ has independence $C-1$,
minimum degree at least three and unique neighbourhoods.

**All vertices of $B$ see both $p,q$ in blue.** More precisely,
$$
           N_G(p)\cap N_G(q)\cap U'=B .
$$
To prove it, let $A$ denote the left side. It is independent in $G$
by K₄-freeness. Every red-independent $(C-1)$-set $S$ of $U'$ meets
$A$. Otherwise adding $p,q$ to $S$ gives an ambient-safe $(C+1)$-set.
Indeed $pq$ is marked, neither new vertex has a bare edge or any
red edge into $S$, and any triangle using just one of them would
have all three edges blue. The two vertices together cannot form a
triangle into $S$ by avoidance of $A$. Thus $A$ is a possible
neighbourhood for $y$ in the completion of $T-y$, forcing $A=B$.
All the indicated spokes are blue by their absence in red.

It follows that $xp,qy$ are also marked, and $xq,py$ are absent
from the host, since a vertex of $B$ with the corresponding triple
would otherwise form a K₄. Write $R=U'\setminus B$ and
$$
 D_x=N_G(x)\cap N_G(p)\cap R,\qquad
 D_y=N_G(y)\cap N_G(q)\cap R .
$$
These are **disjoint independent sets** by the equality above and
K₄-freeness. Each meets every red-independent $(C-2)$-set of $R$.
For example if such a set misses $D_x$, adjoin $x,p,q$. The only
internal edges of the triple are the marked edges $xp,pq$.
None of the three has a red neighbour in $R$. Triangles with two
vertices of the triple are excluded by the two common-neighbour
conditions, and triangles with just one would be all blue.
This proves the assertion by safety, and the argument for $D_y$
uses $p,q,y$.

Since $y$ can be added to any independent set of $H_0[R]$, this
graph has cap $C-2$. Adjoin two adjacent vertices with respective
neighbourhoods $D_x,D_y$. The disjointness and hitting properties
give a triangle-free graph at the same cap, now on $N-2-|B|$
vertices. The two-anchor merge with a pentagon adds seven. Hence
a failure requires
$$
                         |B|\ge5.                            \tag{2}
$$
In particular the marked adjacent pair must lie on at least **five**
red pentagons. Two more restrictions follow from the same traces.

* Each $D_x,D_y$ has at least two members. For each $z\in B$,
  a critical witness in $T$ after erasing $yz$, with $y,z$ removed,
  gives an independent $(C-2)$-set in $R$ avoiding the red neighbours
  of $z$. Thus neither hitting set is empty. A single member $a$
  could not suffice, since $a$ and $y$ are nonadjacent in the
  maximal triangle-free $T$ and have a common red neighbour in $B$.
* Let $J_x$ consist of $w\in R$ with $xw$ blue and $zw$ blue for
  some $z\in B$. This set meets every red-independent $(C-1)$-set $S$
  in $U'$. Otherwise $S\cup\{x,q\}$ would be safe. Indeed $xq$ is
  absent and neither new vertex has a bare edge into $U'$. A
  triangle would need its unique red edge to be $xz$ with $z\in B$,
  forcing a member of $J_x$ in $S$. Therefore $J_x$ cannot be
  red-independent, since then it would give a different neighbourhood
  for $y$ in $T$. It is disjoint from $D_x$ since any common member
  would form a K₄ with $x,p,z$. Hence $x$ has at least $|B|+5$ host
  neighbours, counting $B,p,D_x$ and at least two members of $J_x$.
  The same applies to $y$.

As a consequence this case requires $C\ge |B|+5\ge10$. These
restrictions use the **original** marked middle edge and the actual
terminal signing. No such conclusion for a bare middle edge or a
path appearing only after critical trimming follows from this proof.

## Controls

[paired.py](paired.py) enumerates signed triangle-free links through
five marked neighbours and checks the enlargement and exchange
alternatives at equality. It also constructs the four-cycle repairs
on 17,670 small replacement instances with the retained edge from the
exchange proof. These tests exercise the local mechanism. They do not
posit actual noncolourable inputs of those small orders or replace
the proof for a marked adjacent pair.
