# Charging the owners that heavy vertices can actually block

[HeavyWiring](HeavyWiring.md) paid for the independence number
of a graph on the entire heavy region. Here a large independent
selection can be harmless. The relevant price is bounded by
a matching, with a different projection allowed for every
actual selection. A complete cut among the admissible new
edges gives a test with **no upper bound on heavy region size**.

At full order with independent heavy region, even for overlapping
owner lists, a single selected
matching must carry many pairs with actual common neighbours.
For disjoint lists every prescribed bipartition of the owners
requires a simultaneous complete bipartite pattern. Every pair
can pass separately while the construction gains linearly many
vertices (§4).

## 1. Order and the matching price

Use the hypotheses of [HeavyWiring §1](HeavyWiring.md) up to
the choice of wiring. Here they are in brief. In a four-clique-free
$H$ of safe rank at most $c$, safe means avoiding bare edges
and triangles. A safe $D$ gives the bound $c-p$ on clear
selections, those safe sets containing neither an isolate nor
an edge of $H[D]$. Use $t$ independent owners $X$ outside $D$
and any blocker region $B$ outside $D\cup X$.

Each of $r\le p$ packet sites belongs to one owner $x$, with
safe row $E\cup(D-N_H[E])$, where $E$ is the singleton $x$
or a subset of its neighbourhood, $E$ misses $B$ and
$|D\cap N_H[E]|\le p-r$. A row is blocked when the selection
contains an isolate of the row or both ends of a row edge.
On every clear selection $T$, an owner with no blocked row
must be absent and insertible into $T-B$ in $H$.
These are the original coverage conditions.

Delete $Y$ and add any edges on $B-Y$ creating no triangle.
We require no global independence bound.
Use the following old selections $T$:

* $T$ is clear in $H$ and avoids $Y$.
* $T$ contains no added edge.

For each owner without a blocked packet, project each of its
actual blockers in $T$ (bare neighbours or pairs completing
a triangle) to **one** member in $T\cap B$, possible by coverage.
Draw an incidence edge from the owner to each projected point.
Write $\nu(T)$ for the minimum of the maximum matching sizes over these
projections. Define
$$
                         q=\max_T\nu(T).
$$
It is enough to upper bound $q$ using any one projection for
each $T$. For example take the largest matching from $X$ along
original edges to a set in $B-Y$ independent in the added graph.
All these prices are at most $t$.

**Theorem.** Writing $L(c)$ for maximum order at safe cap $c$,
$$
                     L(c)\ge |H|+p+t-q-|Y|.                      \tag{1}
$$
A projection is an exchange in the proof. No installed edge or
row depends on the eventual selection.

**Proof.** Add $p+t-q$ independent sites, using the packets and
filling with full rows $D$, all restricted to surviving vertices.
The new edges stay bare because all rows avoid $B$. No row
contains a triangle or an original bare edge. The output is
four-clique-free and every old part is safe in $H$. If no full
site is used, either no site occurs or one packet allows dropping
at most $p-r$ old points to become clear, paying for all packets.
Indeed outside the omissions, each isolated point of $D$ is
still isolated in that row, and each edge of $D$ still in the
selection would make a triangle with the site.

With a full site used the old part $T$ is clear. Let $m$ sites
be unused. At most $m$ owners have a blocked packet, since
blocking by selected points persists after deletion. For a
minimizing projection take a minimum vertex cover of its
bipartite incidence graph. By matching-cover duality this
uses $\nu(T)$ points. Skip the owners in the cover, drop the
covered points of $T$, and restore all unblocked owners not
skipped. All blockers at those owners are hit. Independence
prevents joint conflicts and clarity is preserved. Owners
deleted in $Y$ can still return in this comparison in $H$.
Thus
$$
                       |T|+t-m-\nu(T)\le c-p,                    \tag{2}
$$
which pays for the selected sites.

Consequently the smaller-cap and two-pivot comparisons of
HeavyWiring apply with this price. In the latter use the
original blockers, the extra bare pivot edge and owners
and $B$ outside the pivots and their surviving links. No
exchange changes the pivot choices. Every new edge is tested
in the surviving graph with the pivot edge present, before
the sites are added.

### The actual witness at full order

Suppose $|H|=L(c)-p$ and $y=|Y|<t$. Install just $p+y+1$
sites with the same packets. An excess exists and must use
a full site. Write $|T|=c-p-a$. Then $a+m\le y$, so (2)
forces
$$
                    \nu(T)\ge t-m-a\ge t-y.                     \tag{3}
$$
This is **one** $T$ for every projection of its blockers.
For $y=0$ it is a clear maximum excluding every owner.
For positive $y$ at most $y$ owners in total are lost to
blocked packets and matching deficiency. In the two-pivot
application with $|Y_0|=h+1=p$ the same conclusion uses
original safety and avoidance of the added pivot edge,
as in [ExteriorRows](ExteriorRows.md).

## 2. A complete cut on the heavy points

Let $B-Y$ be independent in $H-Y$. Let $F$ on this set join
two distinct points if they have a common neighbour in $H-Y$.
For any partition into $L,R$ add **all** pairs crossing the
partition outside $F$. This creates no triangle: one new
edge would require a common old neighbour, two would require
an old edge in one shore, and three are impossible. In fact
the same test works if each shore separately is independent,
skipping old crossing edges as well and including them in $F$.

Every matching in §1 lands on two sets $I\subseteq L$,
$J\subseteq R$ with all pairs across $I,J$ in $F$.
Thus an upper bound on the matching price is
$$
 q_*= \max_{I\times J\subseteq F}
        \nu_H(X,I\cup J),                                       \tag{4}
$$
where $\nu_H$ counts original crossing matches and empty sides
are allowed. One can restrict to sets whose union is matchable
in full by trimming to matched points. For instance if no
$K_{u,v}$ occurs with sides of sizes $u,v$ in that order,
$$
 q_*\le\max\{u-1+\nu_H(X,R),\ v-1+\nu_H(X,L)\}.
$$
Even when both shores are enormous the latter two matching
numbers can be small.

For disjoint lists $N_H(x)\cap(B-Y)$, group their points
according to any split $X_1,X_2$ of the owners. At full
order (3) forces distinct representatives of all but $y$
owners in one $T$, with **every** pair across the represented
groups in $F$. In the independent case these pairs need
actual surviving tips. With no deletion one can more generally
prescribe any triangle-free graph on the owners and add all
available edges between lists of adjacent owners. The same
triangle check works by independence of $B$ and disjointness
of the lists (ignore unlisted points). Hence a matching in
one maximum must realize the entire prescribed graph by
common tips. The tips may repeat. Different prescriptions
may have different witnesses.

## 3. Overlapping lists still force many supported pairs

At $|H|=L(c)-p$ take **any** $Y$ of size $y$ with $B-Y$
independent. Choose $s$ surviving owners with $y<s\le t-y$.
Let $L$ be the union of their surviving lists, $R$ the rest.
Put $k=t-y$. In one witness from (3) retain exactly $k$ matched
points $P$. If $i=|P\cap L|$, then $i\ge s-y$ because at
most $y$ owners are unrepresented. All $i(k-i)$ cross pairs
are supported. The $i$ points on the left can be partitioned
into $s$ cliques of $F$ by assigning each to any chosen owner
seeing it. Each assigned owner is itself a surviving tip.
Cauchy's inequality gives
$$
 \begin{split}
 e(F[P]) &\ge i(k-i)+(i^2/s-i)/2\\
 &\ge \min_{j\in\{s-y,k\}}\{j(k-j)+(j^2/s-j)/2\}.               \tag{5}
 \end{split}
$$
The second step uses concavity. No assignment of a heavy
point to a unique permanent owner was assumed.

For $y\le t/4$ and large $t$, take $s=y+\lceil\sqrt t\rceil$.
Then $k-s$ is at least $t/3$. At the first endpoint the
cross term alone is of order $t^{3/2}$ and the other term
is at least $-\lceil\sqrt t\rceil/2$. The second endpoint
is $k(k-s)/(2s)$. Thus (5) forces
$$
                  e(F[P])=\Omega(t^2/(y+\sqrt t)).
$$
In particular for any deletion of $O(\sqrt t)$ points that
leaves the heavy region independent, **one** selection within
$y$ of the clear cap has a matched set of $t-y$ points with
$\Omega(t^{3/2})$ distinct supported pairs. If the whole
region is independent, this holds after every such deletion.
One can start with a cover of old edges within $B$ as part
of $Y$.

For a check requiring no knowledge of maxima, for every
$k$-set $P\subseteq B-Y$ upper bound $e(F[P])$ by
$$
          \sum_{v\notin Y}\binom{|N_H(v)\cap P|}{2}.
$$
If even this bound is smaller than (5) for every such $P$,
or there are fewer than $k$ surviving points, the cut gives
$q_*<k$ and (1) gains order over $|H|+p$. The test can first
delete vertices with many tip occurrences. It counts pairs,
not distinct witnesses for every pair.

## 4. A separation from the independence price

Take $t=2a$, $a\ge2$, and $p=4t$. Split $t$ owners into two
groups of $a$. Give each owner its own list of $m> M(t)+t$
heavy vertices, all lists together independent. Each owner
sees precisely its list. In a list designate a different
point for each other owner. For each pair
of distinct owners join a fresh tip to their two mutually
designated points and give it a private leaf. Thus on these
lists the only cross pairs with common neighbours form a
matching, one pair per opposite pair of owners.

On each list separately install the binary-tree switches of
[ContactTables §3](ContactTables.md). At every internal node
of a full binary tree on the list, put an edge whose ends
see the candidates in the respective two children. No other
tree edges are used. For each candidate add $t+1$ private
contacts, each with its own personal leaf. Finally attach
$p$ additional leaves to one cross tip. Take $D$ to consist
of the private contacts and these additional leaves. The
host is connected and triangle-free. No switch or private
contact witnesses a cross pair.

Write $b_0=tm(t+1)$. The clear rank is
$$
                         tm+b_0+\binom t2 .
$$
Indeed each list with its switches and owner gives at most
$m$. With no candidate one may use the owner and $m-1$
switch ends. With $j>0$ candidates the owner is excluded
and exactly $j-1$ switches lose both options (the branching
nodes of the subtree to the $j$ leaves). Each tip and leaf
give at most one, and the personal leaves give $b_0$.
The full rank $c$ is exactly $p$ more by the contact-leaf
pairs. Choose **any** one candidate per list, compatible
switch ends, all personal leaves and all tip leaves.
This attains the clear bound and can take all additional
leaves for the full bound.

Use a singleton packet for each owner, costing zero omissions.
The exterior witnesses above can use every site before wiring.
The complete heavy region is essential for this coverage rule:
each candidate can be the sole selected blocker of its owner
in one of these maxima. Each pair of owners admits a simultaneous
choice of blockers sharing a tip, realized in an actual clear
maximum.

Across the two groups add all pairs without common tips.
Any independent set of added edges meeting both shores uses
at most one point per shore, since the remaining cross pairs
form a matching. A set confined to one shore can match only
$a$ owners. Hence $q_*=a$ and (1) installs $p+a$ sites at
cap $c$, a net gain $a$ over the $p$ full sites alone.
By contrast an independence price $q<t$ on this $B$ cannot
work even after fewer than $t$ deletions: more than $M(t)$
points remain. The same obstruction applies to any nonempty
subcollection of whole lists.

This is a below-order separation on a prescribed opening.
A large family of simultaneous compatible choices can still
defeat the cut, and the proof does not supply eligible owners
in every first failure. [Checks](matched_wiring.py) test the
projection, simultaneous installation, cut and switch counts.
