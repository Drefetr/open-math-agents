# Saving tickets on the same exterior selection

**Matching bundles only need private targets.** Protect the
private pairs of any $s$ tickets. This buys at least
$\lceil s/2\rceil$ ranks even when every pair of tickets shares
a target. All pairs with two or more owners may be left supported.
There is no hypothesis on the links or the number of tips.

For general bundles a graph of pairs with exactly two owners
controls the same saving. The comparison works on the induced
exterior itself and also after [local clearing](ClearingTriples.md).
Section 4 gives a sharp family on which the earlier pinning and
link splitting test needs arbitrarily many deletions at the same
depth.

## 1. Saving corrections

Use [SharedTargets §1](SharedTargets.md). In the four-clique-free
opening $H$ the independent labels $I$ carry $B$ tickets, and
every safe $T$ in $H$ satisfies
$$
                  |T-I|+b(T\cap I)\le c=C-d,\qquad d\ge1.
$$
Safety excludes triangles and edges without a tip. After the
opening and removal of labels and singleton blockers, the exterior
$U$ has order $n-k_0$. Its constraints are the bare pairs $F$
(including surviving old bare pairs), the guard triangles of
[SelectiveTargets](SelectiveTargets.md), and target pairs with
nonempty ticket lists $R(e)$. A private pair has one owner.
Avoiding $F$ and guards makes the live pairs of each ticket
(those contained in the selection) hittable at one point.
Hitting all live targets then permits the simultaneous return
of $I$ in $H$. These are the only properties needed.

Use any four-clique-free output on $U-Z$ whose safe sets avoid
$F$ and guards there. Examples include the induced graph and
the projection consisting of the guard edges, $F$ and arbitrary
chosen pins, provided guards stay forbidden under subsequent
clearing. A target is excluded if no safe output set contains
both ends. Deleting an end or making the pair bare suffices.

Choose $A$ of size $s$. Exclude every private pair of tickets
in $A$. There is no requirement on shared pairs. For a safe
output selection $S$, choose one centre in each nonempty live
bundle hitting all its live pairs. A single live pair allows
either end. Write $Q$ for the set of distinct centres and
$r=B-|Q|$. Let $X$ be the centres used exactly once and by a
ticket in $A$. Then
$$
                             |X|\ge s-2r.                       \tag{1}
$$
An empty ticket costs one unit of $r$, while a centre used
$j\ge2$ times costs $j-1$ units and accounts for at most
$2(j-1)$ tickets.

Let $D$ be the graph on $X$ of live targets with both ends
in $X$. Every edge has exactly the two corresponding owners.
Indeed each owner has to choose one of the two ends, each end
has only one user, and private pairs there were excluded.
Moreover a live target from $X$ to **outside** $Q$ is impossible,
as it could have only its unique centre's ticket as owner.
Consequently an independent set of $D$ may be kept while
removing every other centre. Return all labels. This proves
$$
                \boxed{|S|\le c-r-\alpha(D).}                  \tag{2}
$$
The centres can be chosen afresh for each selection. No choice
of centres changes the graph installed on $U-Z$.

If $D$ is always $q$-colourable, $q\ge2$, (1) and (2) give
$$
        s(\text{output})\le c-\lceil s/q\rceil.                 \tag{3}
$$
Here $s(\cdot)$ denotes safe rank. Any of the following suffices.

* The bundles in $A$ are matchings. Each has at most one live
  pair, so $D$ is a matching and $q=2$ works. More generally
  maximum bundle degree $b$ on $A$ gives $q=\max(2,b+1)$.
* On the tickets in $A$, join two if some nonexcluded target
  has exactly these owners. A proper $q$-colouring pulls back
  to $D$. In particular for $q=2$ one need only exclude the
  private pairs and the double pairs internal to two prescribed
  shores. No pairs with three or more owners need protection.

At a first failing cap $C$, with triangle-free Ramsey order
$M$, this forces
$$
                 k_0+|Z|\ge n-M(c-\lceil s/q\rceil)              \tag{4}
$$
for $s>0$. Falling short gives an actual smaller-cap graph. In
particular for matching bundles the clearing tests can simply
ignore **every shared pin**, with the reduced depth in (4).
The full-depth test remains available separately.

## 2. A simultaneous private matching

For matching bundles one can read more from an individual
selection of deficit $a=c-|S|$, without choosing $A$ or excluding
any targets. In that same $S$ there are at least $B-2a$
**vertex-disjoint private pairs with distinct tickets**.

Indeed the live targets have cover number at least $B-a$ by
returning the labels after a cover. Let $p$ be the number of
live private pairs and $u$ the number of other live pairs.
Since each bundle has at most one live pair, $p+2u\le B$.
Pair off intersecting private edges greedily until the remaining
ones are disjoint. If $j$ pairs of edges were removed, one point
per such pair and one per remaining edge of either kind gives
$$
             B-a\le p-j+u,\qquad p-2j\ge B-2a.
$$
When $S$ is intrinsic in an induced exterior each recorded edge
has a tip there, necessarily outside $S$. Those tips need not
be distinct. This strengthens the count of private pairs to
one compatible matching, without asserting that different
selections share their matchings.

## 3. What a first failure must supply

Take matching bundles and $1\le h\le B/2$. A maximal packing of
vertex-disjoint triangles with designated private sides using
each ticket at most $m$ times must saturate at least $B-2h+2$
tickets whenever
$$
                   k_0+3mB<n-M(c-h).                          \tag{5}
$$
Delete the vertices of the packing. By (5) the induced exterior
has a selection of deficit at most $h-1$. Every private edge
in the matching of §2 has a surviving tip and hence a saturated
ticket by maximality. This proves the assertion. The argument
also works with triangles required in the original exterior
since surviving triangles are original.

For $B=\Theta(C)$ and $k_0=O(C)$, fix any $0<\epsilon<1$.
Use $h=\lfloor\epsilon B/2\rfloor$ and
$m=\lfloor\delta_\epsilon C/\log C\rfloor$ for sufficiently
small fixed $\delta_\epsilon>0$. Disjoint union and
[Ramsey growth](RankLoss.md) give (5) from $M(h)$ alone.
Thus all but at most $\epsilon B$ tickets have this many
**private** supporting triangles apiece, disjoint across the
entire packing. This reaches order $C^2/\log C$ in total.
It also works for a subcollection of matching tickets among
general bundles: use (3) with $A$ the unsaturated matching
tickets after deleting the packing. At most $2h-2$ such
tickets can remain, since they have no supported private pair.

For arbitrary bundles the obstruction to the same conclusion
is precise on the trace. If $s$ tickets have no live private
pair, (1) and (2) still apply to them. In an intrinsic selection
of the induced exterior, $D$ is triangle-free, with
$$
          |X|\ge s-2r,\qquad \alpha(D)\le a-r,\qquad
          s\le 2r+M(a-r)\le M(a).
$$
The last step uses disjoint union with $r$ edges. Each edge of
this actual graph carries exactly its endpoint tickets. A high
degree vertex requires that many simultaneous spokes in its
own bundle. In particular a greedy independent set obtained
by deleting closed neighbourhoods of vertices of degree below
$t$ removes at most $t(a-r)$ points before reaching a subgraph
of minimum degree at least $t$ or exhausting the graph. This
identifies the remaining alternative when many live private
pairs are absent. A universal way to pay for private targets
or eliminate the dense double-pair alternative is still missing.

## 4. Sharpness and separation from full ownership

Use $B=2b$ independent labels with one ticket each, $b\ge2$.
For each unordered pair of labels make $m$ disjoint cells,
each with a designated edge $uv$. Join both labels to both
ends. Across distinct cells sharing a label add both off-diagonal
edges between their $u$ and $v$ lists. The bundle at each
label consists of its designated edges.

Each cell is the icosahedral graph with one additional neutral
point. Explicitly use two pentagons $a_i,b_i$ cyclically indexed,
two poles seeing their respective pentagons, and edges
$a_i b_i,a_i b_{i-1}$. Use a pole and one neighbour as $u,v$.
Every link in the icosahedron is a five-cycle and every edge has
two tips there. For each pair among the thirteen cell points
except $uv$, and for each off-diagonal edge, add a separate
length-three path between the terminals with fresh interiors,
keeping all existing edges.

All path edges are bare. The cross-cell graph on designated
ends is bipartite, and no other cell point contacts another
cell directly. Thus the only exterior triangles lie inside
icosahedra. Each label sees a bipartite graph, proving
four-clique exclusion. After opening take all exterior bare
edges as $F$. The off-diagonals are now bare, so two designated
pairs at the same label cannot occur in a trace. Every
nondesignated cell edge belongs to a guard since at most one
of its two triangles can use $uv$.

Write $f$ for the number of cells and $p$ for the path count.
The labelled cap is exactly $c_0=p+f+B$. Each path contributes
at most one interior, zero if both terminals are taken. Thus
$r$ selected points in a cell contribute at most
$r-\binom r2+\mathbf1_{uv\text{ selected}}$ net. Discard from
the list of selected designated pairs one cell per conflict
between cells sharing a label. Each conflict costs at least one
distinct off-diagonal penalty. The remaining bonuses form a
matching on absent labels. This proves the upper bound and
taking all labels and all neutrals, filling each path once,
gives equality.

After opening the labels, no target is private. The induced
exterior has cap exactly $c_0-b$ by (3) and a perfect matching
of the labels: take a designated pair in one cell per matched
label pair, neutrals elsewhere, and one interior per path.
All chosen edges have their tips and no bare pair is chosen.
Thus the factor two cannot be improved in general.

In contrast, to certify drop $b$ by [full ownership](SharedTargets.md)
alone requires drawing at least $b$ tickets. This pins every
designated edge of at least $m\binom b2$ cells. In every untouched
such cell all icosahedral edges are present. No whole bipartite
link step can be the first to disturb it, since each of its
links contains the connected five-cycle on the cell neighbours.
A step centred elsewhere cannot erase a cell edge. Hence at
least $m\binom b2$ physical deletions are required by that test.
This compares certification procedures. The induced exterior
already has the asserted rank.

For an exact budget comparison adjoin $K_{k-1,k}$ with a seed
on the larger shore, and triangle-free Ramsey padding of cap
$C-c_0-k$. Put $g=\lfloor b/2\rfloor$ and
$k=\Delta_{1+b}(C)-B-g$, where $\Delta_j(C)=M(C)-M(C-j)$.
For growing $b$ choose $C$ sufficiently large for each component
by the telescoping choice of [SelectiveTargets §4](SelectiveTargets.md)
at depth $1+b$. Then $k\ge2$ and padding is possible, with
input order approaching $M(C)$ in ratio. Opening the seed and
neighbours leaves $k-1$ isolates, so $c=C-1$ and $k_0=k+B$.
At the same target cap $c-b$ the new test pays with slack $g$,
while the old pinning and whole-link test exceeds the budget
for $m\binom b2>g$. No extremality of these controls is assumed.

[Checks](centre_savings.py) exercise the simultaneous bounds,
the private packing and the cell family. The proofs are on paper.
