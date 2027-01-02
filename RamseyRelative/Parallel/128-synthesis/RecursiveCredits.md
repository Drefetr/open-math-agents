# Recursive returns and a two-or-three step dichotomy

The credits of [MixedContactTrees §5](MixedContactTrees.md)
can be recomputed **after** a merge. This gives a canonical
partition and a smaller-cap test. A family in §6 needs
arbitrarily many rounds and defeats the single application
even with arbitrary template edges.

At maximum order it also gives this theorem. Let $A,B$ be
disjoint nonempty legal groups with independent union. No
compatible path between them is required. There is a tree
spanning the labels with **all** its edges across $A,B$,
realized either entirely by two-step paths with distinct
common neighbours, or entirely by three-step paths with
distinct middle edges and distinct designated interior
points. In the latter case there are also $\min(|A|,|B|)$
fully vertex-disjoint three-step paths between the shores.
These two choices of paths need not be the same. We do not
claim that all interiors of the tree are disjoint.

## 1. What can be merged

In a four-clique-free graph $G$ of safe cap $C$ prohibit
triangles and bare edges (those without tips). Here are two
settings. In both the exterior $W$ and the tests are fixed
once, before making any merges.

* For independent labels $P$ take $W=V(G)-P$. The tests for
  a label exclude its bare neighbours and each pair forming
  a triangle with it. Write $R_U=N_G(U)$ for $U\subseteq P$.
  Call $U$ legal if $R_U$ is originally safe with each bare
  neighbour of a member isolated in the row.
* At a hub $h$ use $P=N(h)-Z$ and
  $W=V(G)-N[h]-Y$ as in [ClosedRequests](ClosedRequests.md).
  Restrict the preceding tests to $W$. For each triangle
  with two labels and an exterior tip assign the tip to
  one endpoint and exclude it there as a singleton.

Labels passing their tests on an originally safe exterior
selection can all return together. In the hub case the link
itself is originally safe. A row $R\subseteq W$ must be
originally safe. A selection passes it if it avoids all
isolates of $G[R]$ and contains no whole edge of $G[R]$.

Say $R$ credits a block $B$ of labels if, for every originally
safe $T\subseteq W$ passing it, there are $U\subseteq B$
and $D\subseteq T$ with
$$
       |U|-|D|\ge1,\qquad
       U\text{ passes all its tests on }T-D.                    \tag{1}
$$
Both choices may depend on $T$. A useful sufficient rule for
a fixed $U$ is to omit at most $|U|-1$ of its exterior
neighbours and keep every retained singleton test point
isolated in $R$. Drop the selected omissions.

Begin with singleton blocks. Merge two current blocks whenever
some row credits both. Keep a separate mutually nonadjacent
site on each chosen row, seeing exactly that row. A terminal
partition exists and is **independent of the merge order**.
Indeed credits persist on enlarging a block. Starting with
singletons every sequence refines any fixed terminal partition,
by induction, since a merge between its parts would still be
available there. This works also for any fixed menu of rows
and monotone sufficient tests.

**Induction.** Each block $B$ has $|B|-1$ sites. Given any
nonempty selection of $j$ of them and any originally safe $T$
passing their rows, one can certify at least $j+1$ labels
net of drops. Without the last site add the bounds on the
active children. With it, each child having selected sites
supplies their number plus one, and each other child supplies
one by (1). The two units pay for the site and the strict
surplus. Drops are united in the same $T$ and all label
tests are hereditary. This induction explains why later rows
may rely on an entire new block even when they credit none
of its original parts.

## 2. The order tests

Keep $G[W]$ with the sites. No exterior bare edge gains a tip
and no four-clique arises. In every output safe selection the
exterior part is originally safe and passes the selected rows.
At the hub, return $h$ when the site selection is empty.
Otherwise use §1. Thus at maximum order $n=L(C)$ at the least
failing cap, with $M$ the triangle-free Ramsey order, the final
block count $c$ satisfies
$$
             |Y|+|Z|+c\ge n-M(C-1)-1.                            \tag{2}
$$
One may still apply the template test of MixedContactTrees
to these blocks, subtracting its site count on the left.
Every active block already supplies its strict surplus.

In the independent setting take $|G|=L(C)$ at any cap.
For **every** block obtained, its credit rows are pairwise
intersecting. To see this, keep just its merge sites and
replace the block by those sites and two adjacent sites on
disjoint credit rows. Leave the other labels in the graph.
No site touches those labels. There is no triangle through
both new endpoints. At most one is selected. If a merge site
is selected, its system has one surplus to spare. Otherwise
use (1) for the selected endpoint if any. The restored labels
are independent of all untouched labels. This gains one
vertex at unchanged cap, impossible.

There is a simultaneous maximum test across **all** blocks.
Take any originally safe $S\subseteq W$ such that in each
block there is a credit row disjoint from $S$. Install one
such row per block as a site and one additional site on $S$
joined to all these new sites, keeping every merge site.
There is no requirement of disjointness between different
blocks' chosen rows. This increases order by one. Without
the last site each block pays for its own sites by §1 or
(1). With it all the chosen credit sites are absent, so a
single active merge system pays the extra unit. An excess
therefore forces **one original maximum disjoint from all
labels passing $S$**. For example every independent $S$
of this kind is avoided by that maximum.

## 3. The short side of the dichotomy

Now use the full rule (1) on independent labels. A legal group
is in one terminal block since every pair has a legal joint
row. If $A,B$ lie in the same block, write $a=|A|$, $b=|B|$.
We must have
$$
                       |R_A\cap R_B|\ge a+b-1.                  \tag{3}
$$
Otherwise split the intersection into omissions of at most
$a-1,b-1$ respectively. The remaining rows are disjoint
and each credits the block. This applies separately to all
nonempty subgroups on the two sides. In any partition into
$l\ge2$ parts choose one representative per part using both
shores. By (3) at least $l-1$ different common neighbours
occur across parts. The rainbow tree argument of
[TerminalBanks §2](TerminalBanks.md) gives the two-step tree.

## 4. Different blocks force three-step paths

Suppose $A,B$ lie in different blocks. We specify a single
bipartite graph of physical contacts. Its two sides are
subsets of $R_A,R_B$ respectively, with **no duplicate
physical point**. Put $X=R_A\cap R_B$.

* For every bare edge or triangle in $R_A\cup R_B$, choose
  one edge between the two private parts $R_A-X,R_B-X$.
  Such an edge exists since neither legal row contains the
  forbidden clique.
* For every edge $xy$ in the union with $x$ a bare neighbour
  of a label in $A$, include $xy$ with $x$ on the first
  side and $y$ on the second. Use the reverse rule for $B$.

The second rule is consistent. Such a $y$ is outside $R_A$
by isolation. If $x$ is shared it has no neighbour in $R_A$,
so it cannot serve on the opposite side in another such
edge. Private points always use their own side. Keep any
one fixed set of the first choices throughout.

For nonempty $U\subseteq A,V\subseteq B$ restrict the two
sides to points adjacent to $U,V$ respectively. **Every
vertex cover** of this restricted graph uses at least $|U|$
first-side points or at least $|V|$ second-side points.
Indeed otherwise remove the first payment from $R_U$ and
the second from $R_V$, and take the union as one row.
A surviving forbidden clique would still have its chosen
private edge, necessarily present in the restriction.
A retained bare neighbour of $U$ having an induced neighbour
would still have its second-rule edge since that neighbour
is private to $B$. The same holds in reverse. In particular
a shared point paid on just one side may remain from the
other. We require isolation for the side on which it is
**retained**, and can drop it from $T$ when certifying the
side that paid for it. This row credits both blocks, which
is impossible.

Connect labels to their own ports by all original incidences,
directing the four layers from $A$ to $B$. A vertex separator,
terminals allowed, costs at least $\min(a,b)$. Otherwise the
remaining labels give nonempty $U,V$ and the deleted ports
violate the cover bound. Vertex-capacitated flow gives the
claimed disjoint paths.


## 5. A spanning tree using the same projection

Offer every path in the four layers as a possible edge on
the labels. Give it two columns in two separate matrices.

1. The signed incidence column of its label pair.
2. For middle edge $xy$, the column $e_x+t_{xy}e_y$ in
   port coordinates. Use one independent indeterminate per
   physical edge, reused for all paths with that edge.
   Work over the rational function field.

Independence in the first matrix is the forest condition.
In the second it means distinct middle edges with a distinct
representative endpoint per edge. Indeed repeated edges give
identical columns. On distinct edges, a square minor has a
nonzero term for every such assignment onto its row set,
with different monomials for different assignments.

For any partition into $l\ge2$ parts the second rank of
paths across parts is at least $l-1$. Again choose one
representative per part using both sides and let $U,V$
be their sets. Every edge of the restricted graph of §4
supports a crossing path. In each connected component with
$e$ edges and $v$ vertices the second rank is $\min(e,v)$.
Orient a spanning tree away from a root, assigning each edge
its child. If an extra edge exists, root at one of its ends
and assign it that root. This attains the evident bound.

If the sum of ranks were at most $l-2$, allocate their units
arbitrarily between budgets $|U|-1$ and $|V|-1$ totalling
$l-2$. A component costing $e$ can be covered by choosing
one endpoint per edge on the allocated side. In a component
costing $v$ at least one allocation covers its whole shore
since the shore sizes sum to $v$. This contradicts §4.

For completeness the rank test suffices by the following
linear exchange argument. Choose a largest common independent
set $F$ of columns. Start at all outside columns addable in
the first matrix and seek an outside column addable in the
second. Draw arcs from outside to inside for allowed single
exchanges in the second matrix, and from inside to outside
for exchanges in the first.

A shortest such path $x_0,f_1,x_1,\ldots,f_s,x_s$ augments
$F$ by replacing the displayed inside columns by all the
outside ones. In the first matrix $x_0$ escapes the span.
For $j>0$, $x_j$ lies in the span, has nonzero coefficient
at $f_j$ and zero at every earlier $f_i$, by shortestness.
This triangular matrix proves independence. Read backwards
for the second matrix.

Thus there is no such path. Write $D$ for the reachable
columns. In the first matrix every unreachable outside
column is spanned by $F-D$, and in the second every reachable
outside column is spanned by $F\cap D$. Partition the labels
into the $l$ components of $F-D$, including isolates. All
crossing paths are reachable by the first span statement.
Thus $|F\cap D|\ge l-1$ by the second rank bound (trivial
for $l=1$). Adding $|F-D|=a+b-l$ gives the spanning tree.

## 6. A separation of unbounded depth

Use $2^d$ blocks of two labels indexed by binary strings
of length $d\ge2$. Join the hub to every label. Give each
label a private pendant neighbour and give all labels three
common exterior neighbours. For bit zero make one exterior
edge, and for each higher bit make three separate edges.
Each label sees just the endpoint indexed by its bit on
each such edge. Use no other edges. The graph is triangle-free.
Its cap is one plus the exterior independence number, by
replacing labels with absent pendants and conversely returning
the hub. This is a test at a fixed hub below Ramsey order.

The initial legal pair components are exactly the two-label
blocks. A differing bit forces an exterior bare edge in the
union. Use the full rule (1). Any row crediting a block must
contain at least two of the three common points. Otherwise
the two omitted points alone pass the row and cost two drops
for any nonempty return. Thus all credited rows intersect.
No row credits two blocks differing in any higher bit.
On the three edges of that bit the independent row must
miss at least two endpoints for one of the blocks, and
those two again pass together. Consequently in the single
application of [MixedContactTrees §5](MixedContactTrees.md)
every extra site must credit one sibling pair and all extra
sites are independent. Two sites on the same sibling pair
violate the strict count. At most $2^{d-1}$ extra sites fit
after installing one pair site per initial block.

Instead merge from the low bit upwards. Before bit $i$
each child has $2^{i+1}$ labels, with the lower bits free.
Take the neighbourhood union of both children on the
exterior, retaining only one endpoint per exterior edge.
For each lower bit edge both children pay one omission.
On the current bit divide the omissions as evenly as possible.
Higher bits cost nothing. At bit zero each child pays at
most one. At $i\ge1$ each pays at most
$$
                    1+3(i-1)+2=3i\le 2^{i+1}-1.
$$
Thus each row credits both children. This yields a single
block, losing just two vertices including the hub and dropping
one rank. Starting with the pair components, binary merging
to one block needs at least $d$ parallel rounds by doubling.

[Checks](recursive_credits.py) exercise the cover argument,
the tree and representative conditions, and the physical
merge family. These are paper results. Neither the dichotomy
nor the merge rule guarantees a sufficiently small terminal
partition at a marked hub of a first failure.
