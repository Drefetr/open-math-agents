# Shared neighbours and unavoidable pentagons at a hub

The private-blocker case of [HubCodes](HubCodes.md) has a sharp
obstruction when candidates share distant neighbours. It forces
actual maxima, including a simultaneous product of choices in
separated regions. A marked-hub family realizes the product and
defeats every pair of individually enforcing safe rows on the
undeleted opening. It fails a smaller-cap order test.

## 1. The common maximum and its matching

Take a four-clique-free graph $G$ of maximum order $L(C)$ at
safe cap $C$. Safety excludes triangles and edges in no triangle
(bare edges). No secondary objective is needed. Fix any $h$,
write $X=N(h)$, let $B$ be its distance-two layer and let $D$
contain the remaining points other than $h$.

For **every** induced bipartite $Z\subseteq D$ there is one
maximum $T$ containing $h$ and missing $Z$. Indeed replace $h$
by two nonadjacent sites, each seeing $X$ and one shore of $Z$.
These are safe rows with the extra points isolated. An excess
must use both sites, and replacing them by $h$ gives the claimed
maximum, as in [HubCodes §1](HubCodes.md). This is the two-shore
veto with an order gain, permitting any marked link at $h$.

Take independent candidates $A\subseteq D$ and put
$F=A\cup(N(A)\cap D)$. For each $a\in A$ the blockers are the
bare neighbour singletons and the opposite pairs of triangles
at $a$. In the **same** $T$ choose any one point of each blocker
contained in $T$, separately for each candidate. Then all
candidates have distinct representatives in these lists, with
$a$ itself added to its list when $a\in T$.

Indeed for any $I\subseteq A-T$ drop all its projected points
and insert $I$. This is safe by independence and the definition
of the lists. Maximality forces at least $|I|$ projected points,
so Hall applies. They lie outside $A$ and the candidates already
in $T$ take themselves. This also proves the assertion with
adversarial projections of marked blockers.

For a purely physical bound let $r_B(A)$ be the largest matching
from $A$ along original edges into any single originally safe
subset of $B$. For $U\subseteq F$ with $G[F-U]$ bipartite,
use $Z=F-U$. The representatives not in $B$ belong to $T\cap U$.
Writing $s_G$ for safe rank with original tips gives
$$
           |A|-r_B(A)\le |T\cap U|\le s_G(U).                 \tag{1}
$$
Thus if some such $U$ has rank below the shortage, the two
rows above give a cap-preserving gain of one vertex.
The minimum rank of an odd-cycle transversal in $F$ is the
relevant price for this test. No independence assumption on
the induced link graphs is needed.

## 2. A sharp form for two unmarked candidates

Let $i,j\in D$ be nonadjacent and all their incident edges bare.
Suppose no distinct $x\in B\cap N(i),y\in B\cap N(j)$ can be
selected safely together. This includes unique last contacts
joined by a bare edge. The set of possible distant representatives
$F$ from Section 1 must contain an **induced pentagon**
$$
                        i,z,j,e,d,i
$$
with $z$ a common neighbour in $D$ and $d,e$ exclusive neighbours
of $i,j$ respectively. Indeed each neighbourhood is independent.
With no common neighbour, colour $i$ with the neighbours of $j$
and conversely. Without a crossing edge between exclusive
neighbours, colour $i,j$ together and all neighbours opposite.
Either colouring contradicts (1). A common neighbour and any
crossing edge now yield the indicated cycle with no chord.

In fact a maximum through $h$ must meet $F$ by the matching
argument with $Z$ empty, applied to **any** such maximum.
If the common neighbour is unique, deleting it from $F$ makes
the rest bipartite. Hence some maximum meets $F$ just there.
When $F$ is itself a pentagon, every vertex can be its sole
selected point. For any collection of such pentagons with
disjoint anticomplete vertex sets, prescribe one point in each.
Veto the remaining paths together. The resulting **one maximum**
realizes all prescriptions at once, giving at least $5^s$
different maxima for $s$ pentagons. More generally it suffices
that the union of the vetoed sets be bipartite.

## 3. Realizing the obstruction with a marked hub

Here is a control for every $s\ge1$. Use $s$ disjoint pentagons
in the displayed order. Each gets five private pairs
$P_{k,0},P_{k,1}$, $0\le k\le4$, joined within each pair.
For $k=1,2$ join $P_{0,b}$ to $P_{k,1-b}$ for both bits $b$.
Thus taking one per pair forces the first three choices equal.
Attach each pentagon point to the **opposite** point of each
listed requirement, so selecting it requires the indicated values
if all five pairs are represented.

| point | required values |
|---|---|
| $i$ | $0=0$ |
| $j$ | $0=1$ |
| $d$ | $1=0,\ 3=1$ |
| $e$ | $2=1,\ 4=1$ |
| $z$ | $3=0,\ 4=0$ |

In the table the left number is the pair index. Each single
point extends to five compatible pair choices. Each nonadjacent
pair of pentagon points imposes inconsistent requirements.
Hence the block rank is six, attained with any prescribed
single pentagon point. Here every block edge is bare. The
pair graph is bipartite by value, adjacent pentagon points
have no shared attached point, and each point's attachments
are independent.

Take vertices $p,q,r,t$ and edges $pq,pr,qt$. Give each of
the $10s$ pair points and both $r,t$ a separate new neighbour
called a guard. Take $10s+3$ independent vertices each seeing
all $10s+2$ guards, and at one such vertex $h$ add $hp,hq$.
These are all edges. The only triangle is $hpq$. The distant
layer consists precisely of the pentagons. Each $i,j$ has
just one distance-two neighbour, and these are the ends of
the bare pair of index zero.

The cap is $C=16s+5$. The guards and their common neighbours
contribute at most $10s+3$, the blocks at most $6s$ and the
four remaining points at most two by $pr,qt$. Take all common
neighbours, $r,t$ and any of the indicated block maxima.

**Failure on the entire row menu.** Replace $h$ by any two or
more sites, retaining $G-h$. Each row must be originally safe
and individually enforce $h$, meaning every originally safe
exterior selection passing that row admits $h$. Even arbitrary
edges among the sites cannot give cap $C$.

Indeed testing each guard singleton forces every guard to be
an isolate in every row. This excludes the pair points, $r,t$
and all the other common neighbours from the rows. Each row
meets each pentagon in an independent set because its edges are bare.
Any two rows together therefore miss at least one point per
pentagon. Choose the maximum just described with those points
as its sole pentagon choices. Its exterior part misses both rows
entirely. It stays safe, and both sites can be selected with it.
Even an edge joining them has a guard tip. This gives $C+1$.
No compatibility assumption on the two different row choices
was used.

The control has order $35s+9$, below the disjoint pentagon
and edge bound $M(C)\ge 2C+\lfloor C/2\rfloor$. More locally,
delete one whole block and its ten guards for cost 25. Any
remaining intrinsically safe selection can take six points
of the block back. The same argument for $a$ blocks costs
$25a$ for a drop of $6a$, affordable for all large $a$ since
$\Delta_{6a}(C)\ge M(6a)$ by disjoint union and
[Ramsey growth](RankLoss.md). Thus the family is excluded
at first-failure order. The pentagons alone need not have these
small outside neighbourhoods. The unresolved case is when
the common maxima persist and the supporting regions also
meet the Ramsey deletion prices. [Checks](remote_pentagons.py).
