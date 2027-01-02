# Recovering an exceptional deletion with two cap bounds

A site can use returns in the remainder until those run out.
Only then must the sites jointly recover enough of the deletion.
This gives a smaller-cap construction on the exceptional sets of
[RankResilience](RankResilience.md). In the tight case the first
surplus has an exact test for the counting rule below. A control
requires arbitrarily many sites to collect it even when all the
contacts can be chosen freely in the specified domain.

## 1. A fixed opening

Let $G$ be four-clique-free at safe cap $C$. Safety excludes
triangles and edges without a common neighbour. Use a deletion
$E$ with $s(G-E)\le c=C-d$, $d>0$. Write $R=G-E$ and
$k=M(c)-|R|$, where $M$ is triangle-free Ramsey order. At a
least failure of order $M(C)+e$,
$$
                  k=|E|-\Delta_d(C)-e\ge0.
$$
Take independent relays $P\subseteq V(R)$ and terminals
$A\subseteq E$ with $P\cup A$ independent in $G$. Leave
$W=V(R)-P$ in place. Install mutually nonadjacent sites with
rows in $W$ safe in **$R$**. Thus no four-clique occurs and
no edge bare in $R$ receives a tip. The exterior part $T$
of a safe output set is safe in $R$, hence in $G$. At every
selected site it misses the row isolates and contains no row edge.

For a set $J$ of sites let $P(J)$ be the relays whose blockers
in $R$ lying wholly in $W$ are all tested by the selected rows.
A blocker is a bare neighbour singleton or an opposite edge of
a triangle. A test either pins one point as an isolate or
contains the opposite edge. Define $A(J)$ similarly using
blockers in **$G$**. Different blockers at one point may be
tested by different sites. These lists are monotone in $J$.

**Two bounds.** It is sufficient to require for all $J$
$$
             |J|\le |P(J)|+(|A(J)|-d)_+.                       \tag{1}
$$
Indeed $T$ can take $P(J)$ in $R$ and can take $P(J)\cup A(J)$
in $G$. For the latter use safety of the first insertion in
$R$, then independence of the labels. Thus
$$
 |T|\le\min(c-|P(J)|,\ C-|P(J)|-|A(J)|).
$$
This proves cap $c$ on one fixed output. With $m$ sites the gain
over $R$ is $m-|P|$, so **$m-|P|>k$ contradicts comparison**.

If $s_G(V(R))\le c$ with original witnesses, one may instead
use $G$ for every row and blocker test and for both insertions.
This applies to (1) of RankResilience. The intrinsic version
does not presume this stronger deletion hypothesis.

## 2. A circuit for the first surplus

One can preassign to each site a list of relays that it tests
individually. Write $L(J)$ for their union. Use (1) with
$L(J)$ replacing $P(J)$, still combining terminal tests.
For a fixed relay graph and prescribed site menu, an installation
gaining at least one over $R$ by this rule exists exactly when
there is a minimal Hall-deficient sublist $J$ with
$$
                         |A(J)|\ge d+1.                         \tag{2}
$$
Here unused relays may be left in place **provided** restoring
them does not alter the tests, as clarified below.

Indeed a successful list longer than the relay count has a
minimal deficient sublist. It has $|J|=|L(J)|+1$, so (2)
follows. Conversely every proper sublist fits on its relay
union alone and the full list fits by (2). Use just those
sites and open only the relays in $L(J)$. For the stated
independent pool, relays put back are anticomplete to all
requested labels, so no new blocker appears. Keep all original
row sets unchanged. Their induced graphs and original support
tests are unchanged too. This proves the converse when the
opening can shrink. If all relays must be removed, the sublist
only certifies a gain over its own smaller opening.

For example use one site per node of a tree and one relay per
edge, tested at both ends. Any proper set of nodes can be
matched to incident edges by rooting at an omitted node.
Only the full tree needs to guard terminals. In particular
the two ends of a path can guard incompatible regions and
all intermediate nodes can add their own tests. This uses
[RequestTrees](RequestTrees.md) inside the remainder. The
extra rank comes from different points outside it.

## 3. Arbitrary slack and a colouring test

Let $b=k+1$ and use $m$ sites with $m-b$ relays. Suppose all
sites individually guard all relays. Take $d+b$ terminals
and require **each blocker at each terminal to be tested by
at least $b$ different sites**. Up to $m-b$ selected sites
use the first bound alone. More than that miss fewer than $b$
sites, so all terminals return and (1) pays even $m$ sites.
This gains $b$ as required. For a tree or other relay assignment
one can use (1) directly instead of the uniform repetition.

For a physical test put $U=N_R(P)\cap W$ and assume it is
safe in $R$ with all bare relay neighbours isolated. Take
$V\subseteq W-U$ anticomplete to $U$ meeting every terminal
blocker in $W$. Give each point of $V$ a set of $b$ colours
from $m=|P|+b$, disjoint at adjacent points in $G[V]$.
Use $U$ plus each colour class as a row. All the additional
points are isolated in their row. Thus at a first failure
**every such $V$ has $b$-fold chromatic number above $|P|+b$**.
Disjointness is required between adjacent points, with no
disjointness between different site rows. This version is
sufficient only. Terminal edges may also be tested intact.

## 4. What this gives at the five-point obstruction

Use the unmarked pair $i,j$ and the five-point set $F$ of
[RemotePentagons](RemotePentagons.md) in a least failure.
Delete $E=F$. The original rank drops at least one by
[RankResilience §1](RankResilience.md). The inherited
[merge inequality](CrossingErasures.md#6-rigidity-at-partition-gap-one)
gives $\Delta_1(C)\ge4$ in this range. Hence
$$
       5\ge\Delta_1(C)+e\ge5.
$$
Equality forces $e=1$, $R$ of full order $M(C-1)$ and both
its intrinsic and ambient ranks exactly $C-1$. This is the
actual induced remainder. No independent choice of extremizer
is made.

Put $X=N(i)-F$ and $Y=N(j)-F$. They are independent. Each
maximum in $R$ must hit $X\cup Y$, or it could take both
candidates. Each side is nonempty, since a single independent
row could otherwise be added to $R$ at unchanged cap.
If they intersect then both are the same singleton: a shared
point cannot be bare-adjacent to another neighbour of either
candidate, and any distinct cross pair must be bare. This
singleton is likewise impossible. Thus $X,Y$ form a complete
bare bipartite graph, and every maximum hits exactly one shore.
Also $|X|+|Y|\ge\Delta_1(C-1)$ by deleting both shores.

The new restriction applies to **every nonadjacent pair**
$u,v$ of the deleted pentagon. No path of independent relay
labels in $R$, independent also from $u,v$, can have successive
joint requests from $u$ to $v$. More precisely use the path
$u,p_1,\ldots,p_t,v$ and one site per successive pair,
testing that pair's blockers on the remaining exterior.
There are $t+1$ sites. Section 2 gives a gain of one if
these rows exist, including for $t=0$.
For $i,j$, even one relay $p$ whose row is anticomplete
and disjoint from both shores would work. Indeed take
$N_R(p)$ with $X$ on one site and with $Y$ on the other.
Thus the two shores together dominate $R$ within distance
two. More generally on any fixed independent extension,
no component on the relays can touch two nonadjacent
terminals. For this last assertion take a shortest connecting
path between nonadjacent terminals **using only relays
internally**, with joint tests that remain valid on restoring
unused labels, as ensured by independence. Paths through other
deleted terminals are not covered.

## 5. A control needing arbitrarily many rows

Fix $m\ge2$. Use a triangle-free graph $J$ of chromatic number
$m$ with a proper $m$-colouring. For completeness start with
an edge. At each step add one independent copy per old point
seeing its old neighbours, and a vertex seeing all copies.
This preserves triangle-freeness and needs one additional
colour. Otherwise recolour each old point of the last vertex's
colour by its copy's colour, eliminating that colour on the
old graph. The reverse bound uses old colours on the copies
and a fresh colour on the last vertex.

Give every vertex of $J$ a private pendant. Add a separate
edge $xy$. Add $m$ independent terminals, one seeing each
colour class, with the first also seeing $x$ and the second
also seeing $y$. Finally add $m-1$ relays with one private pendant each. The
whole graph is triangle-free. Write $q=|J|$.
Deleting the terminals leaves rank $c=q+1+(m-1)$ by the
pendant edges and $xy$. The original rank is $c+m-1$.
Using all terminals costs the edge choice and is attained
with the pendants of $J$ and the relays. Using fewer gives the same
upper bound. Hence $d=m-1$ is the actual rank drop.

Open the relays and use $m$ rows, all relay pendants plus the colour classes with
$x,y$ appended respectively to the first two. Section 3 with
target gain one ($b=1$ here, independent of Ramsey slack)
applies. Directly, all sites together exclude all of $J,x,y$,
and all relay pendants. Any nonempty smaller selection
excludes all relay pendants and fits as well. The gain over the remainder
is one. **Every positive gain under (1)** using only these
relays, even opening a subset, requires all $m$ terminals
tested on the full list. Every vertex of $J$ must therefore
be pinned. Since rows in a triangle-free host must be
independent, at least $m$ rows are necessary. In particular
no one row can supply even one site by terminal credit alone.

The control separates the certification rules below Ramsey
order. Its relays are deliberately simple and it does not
exclude other ways to add sites. The open issue is forcing
one of the simultaneous installations at the actual slack.
[Checks](relay_recovery.py).
