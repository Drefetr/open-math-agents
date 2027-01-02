# Paying a Ramsey template from one active blocker

A shared blocker can prevent **every** requested pivot from
returning. In that case a single such blocker can also pay
for **all** selected sites. The substitutes need not be
neighbours of any pivot. The price below gives a packing of
actual residual blockers at maximum order.

## 1. One fixed installation

Let $G$ be four-clique-free of safe cap $C$. Safety excludes
triangles and edges with no common neighbour. Open an independent
set $A=\{a_1,\ldots,a_t\}$ and put $W=V(G)-A$. Use the original
blockers of each $a_i$ on $W$, its bare neighbour singletons
and the edges of its link. All tests of old safety below use
**the full graph $G$**, even on sets contained in $W$.

Choose disjoint rows $D_1,\ldots,D_t$ in $W$ with safe union
$D$. The tests of row $i$ are singleton points isolated in
$G[D]$ belonging to $D_i$, and edges within $D_i$. One may
also use the more local version in Section 3.

Certify each blocker $F$ of $a_i$ by either rule.

* **Direct.** It contains a test of row $i$.
* **Substitution.** For each $j=1,\ldots,t$ choose a test
  $P_j(F)$ of row $j$. Whenever $T\subseteq W$ is originally
  safe and contains $F$, the set
  $T\cup\bigcup_j P_j(F)$ is originally safe.

The second rule has a local sufficient check. Write $P$ for
the union of the tests. For each original forbidden clique
$B\subseteq W$ meeting $P$, require $F\cup(B-P)$ unsafe.
This is also necessary for the displayed union property,
by taking that set itself as $T$ if safe. Thus the check
uses only singletons, pairs and original forbidden cliques.
It allows many blockers to use the same tests.

Let $\mathcal E$ be the remaining uncertified blockers, keeping
one copy of each physical set. Pay any $Y\subseteq W$ meeting
all of $\mathcal E$. **Theorem.** There is a graph of order
$$
                 |G|-|Y|+M(t)-2t                               \tag{1}
$$
and cap at most $C$, where $M(t)$ is maximum triangle-free
order at independence number at most $t$.

Take a triangle-free extremizer with an independent set of
$t$ anchors (otherwise add an isolate). Install the graph on
its nonanchors as sites on $G[W-Y]$. Each site sees precisely
the surviving rows indexed by its anchor neighbours. Its row
is safe, so it creates no four-clique or support for an
original bare edge. Adjacent sites have disjoint rows by
triangle-freeness and disjointness of the $D_i$. Thus site
edges are bare. A selected site excludes every surviving
test of each requested row, by a bare contact or a triangle.

Let $I$ be the selected sites and $T$ the exterior part of a
safe selection. Then $T$ is originally safe, $I$ is independent,
and its anchor neighbourhood $J$ has size at least $|I|$,
since one can append all unrequested anchors to $I$.

If all $a_j$ for $j\in J$ can individually return to $T$ in
$G$, they can return together. Otherwise take **one** actual
blocker $F\subseteq T$ at a failed request. It escaped $Y$ and
cannot be direct. For every $j\in J$, $P_j(F)$ has a point
outside $T$, either deleted or excluded by a selected site.
These points are distinct and all can be appended to $T$ in
$G$ by substitution. Either way $|T|+|I|\le C$. Deleted
substitutes are legitimate because the comparison is in $G$.
In particular no charge is due for a paid vertex also used
in other certificates.

## 2. What maximum order forces

At $|G|=L(C)$ equation (1) forces
$$
 \tau(\mathcal E)\ge M(t)-2t,\qquad
 \nu(\mathcal E)\ge \lceil(M(t)-2t)/2\rceil .                    \tag{2}
$$
Indeed the union of any maximal disjoint family hits all
remaining singletons and pairs. The price holds for every
choice of rows. It needs no mark or twin tie-break. It is
nonvacuous already from disjoint pentagons for $t\ge2$.

Here is a consequence using no preassigned substitutes.
Suppose $A$ consists of $t$ twins with common neighbourhood
$K$. Partition $K$ by identical original open neighbourhood.
Call classes of size below $t$ small. Then **at least
$M(t)-2t$ points of $K$ lie in small classes**. More precisely
there is a packing as in (2) of bare contacts or opposite
link edges meeting small classes.

To see this, give each row one different representative from
each large class. Their union is safe as a subset of $K$.
Every bare blocker in a large class has a singleton test
in each row. An edge between large classes has an edge test
in each row. These are substitutions because a safe set can
be completed on any twin classes it meets. A new forbidden
clique would project back to one already present. Pay the
small classes. In particular, if a twin class has size $w$,
the bound holds simultaneously at all $t\le w$ by opening a
subset. This statement concerns arbitrary maximum-order
graphs, where twins are allowed.

### Arbitrary pivots and exterior equivalence

In fact let $K=N_G(A)$ be safe with every bare neighbour of
a pivot isolated in $G[K]$. No equality of pivot rows is
needed. Partition $K$ into classes of points having identical
lists of forbidden cliques on $W$ after removing the point
itself from each incident clique. Use the original lists,
including bare pairs only when originally bare. Refine by
identical open neighbourhood in $G[K]$. Two points with equal
lists cannot occur together in a forbidden clique, since one
list would mention the other point and its own list cannot.
Hence completion of all represented classes preserves original
safety on $W$, by replacing points of any alleged violation
one at a time. Edges of $K$ replicate by the refinement.

Use one representative per large class in each row as before.
All residual blockers now touch classes of size below $t$
in this **exterior** partition. One can additionally certify
private blockers directly by placing all points of small
classes adjacent to just one pivot into that pivot's row
(point by point, using its own unique pivot). Then only a
blocker meeting a small class and lacking a direct test
needs payment. This allows unequal pivot neighbourhoods even
when all full-graph twin classes are trivial.

## 3. Sparse rows and the exact scope

One may use any triangle-free site graph with requests such
that every independent site set requests at least its size
in distinct indices, as in [SparseRequests](SparseRequests.md).
It suffices that each site's combined row is safe and rows of
adjacent sites are disjoint. A singleton test need only be
isolated in every combined row requesting its index. With $q$
sites the right side of the transversal bound becomes $q-t$.
Even the tests may depend on the independent site selection,
provided the graph is fixed and each requested index supplies
a disjoint missing point in the substitution proof. No
compatibility between different blockers is required.

For an elementary example take $t\ge2$ pivots with private
bare leaves $y_i$ and common neighbours $a,b$ joined by an
edge. Give $ab$ another tip $z$. For each $j$ add a triangle
$p_j q_j r_j$ and the edge $ar_j$. There are no other edges.
The graph is four-clique-free and has distinct open
neighbourhoods. The common blocker $ab$ stays supported after
opening. Set $D_j=\{y_j,p_j,q_j\}$. The private demands are
direct. Whenever $a,b$ occur, every $r_j$ is absent because
$ar_j$ is bare. Hence **both** $p_j,q_j$ can be included for
every $j$, providing all edge tests at once.

Every pair of original pivot rows overlaps, so a site edge
between nonempty requests using those full rows is impossible
under the disjointness rule. With only independent sites the
request inequality permits at most $t$. The substitute rows
permit $M(t)-t$ sites with the very same opening and no
additional payment. The alternative branch really occurs.
Take $a,b$ and one site with a nonempty request. This is safe
in the output, and no original pivot can return to its exterior
part. The example is below extremal order and tests the
mechanism only.

The unresolved step is to find an independent opening and
legal rows violating (2) in a least failure, or exploit the
packings across such choices. In particular a large twin
class is not assumed in the general installation.

[Checks](substitute_rows.py) use actual graph supports, including
a payment that removes part of a substitute pair.
