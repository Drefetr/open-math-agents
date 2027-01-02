# Returning the hub on closed requests

Dense three-step paths can split the compatible pairs at a hub
into arbitrarily many components. Each component can sometimes pay
its **full** size. In particular this works when all requests in
a component share a physical point, every link edge has another
tip and the link has unrestricted chromatic number.

The extra return is the hub itself. We have to reserve it only
for selections which exhaust their requested labels. Those
selections are closed under a directed graph of our choosing.
This changes which contacts have to be separated.

## 1. One site per label

Use a four-clique-free $G$ of safe cap $C$. Safe sets avoid
triangles and edges having no common neighbour. Fix any hub
$h$, for example the one in [TopComponents](TopComponents.md).
Put $X=N(h)$, pay $Z\subseteq X$, $Y\subseteq V(G)-N[h]$,
and write $P=X-Z$, $W=V(G)-N[h]-Y$. Keep $G[W]$.

Use the simultaneous return test of [HubForests §1](HubForests.md).
In detail, assign every triangle $ijv$ with $i,j\in P,v\in W$
to one of $i,j$. For each label require absence of

* every originally bare neighbour in $W$,
* every tip assigned to the label,
* every pair in $W$ forming a triangle with the label.

A site with row $R\subseteq W$ requires $R$ safe in $G$.
Passing its test means avoiding all isolates in $G[R]$ and
containing no edge of $G[R]$. It may request any labels whose
requirements follow on originally safe exterior sets passing
this test. These implications can be tested on the individual
forbidden singletons and pairs by heredity. The same ownership
is used throughout. More generally it suffices that the union
of requests on any simultaneously passing sites can be added
to the same originally safe exterior selection.

Choose $A\subseteq P$. Install a site for each $i\in A$
requesting $D_i\subseteq P$ with $i\in D_i$, using row $R_i$.
Draw arcs $i\to j$ for every $j\in D_i$. For $B\subseteq P$
let $K(B)$ be its forward closure, including $B$.
Choose a triangle-free graph $Q$ on the sites, joining only
sites with disjoint rows. Install its edges as well.

**Theorem.** For each singleton $B=\{i\}$ with $hi$ originally
bare and each edge $B=\{i,j\}$ in $G[P]$, require
$$
     K(B)\not\subseteq A\qquad\text{or}\qquad
     Q[K(B)\cap A]\text{ contains an edge}.                    \tag{1}
$$
Then the output has cap at most $C-1$ and order
$$
            |G|-1-|Y|-|Z|-|P-A|.                               \tag{2}
$$

Indeed no new triangle uses two sites. Each row is triangle-free
and every edge it supports was supported in $G$. Hence there
is no four-clique and the exterior part $T$ of an output safe
selection is originally safe, even with restored supports.
Its sites $J$ are independent in $Q$ and their rows pass,
since site edges are bare and cannot support a row contact.
Thus $T$ can take $U=\bigcup_{i\in J}D_i$ in $G$.
If $|U|>|J|$ we have gained the required point. Otherwise
$J\subseteq U$ forces equality as sets. Thus $J$ is closed.
By (1) it contains no blocker of $h$. As $h$ misses $W$,
we may add $h$ to $T\cup J$ in $G$, also when $J$ is empty.

In fact (1) is exact for excluding closed independent sets
containing a blocker. If it fails, $K(B)$ itself is one.
This need not give an actual excess at cap $C-1$.

At maximum order $n=L(C)>M(C)$ at the least failing cap,
where $M$ denotes triangle-free Ramsey order, every such
choice satisfies
$$
     |Y|+|Z|+|P-A|\ \ge\ n-M(C-1)-1=:s.                         \tag{3}
$$
Here $s\ge2$ by disjoint union with an edge. Orienting each
tree towards one omitted root recovers the ordinary component
price. A root can instead request itself, in which case any
closed selection reaching it from a descendant includes the
whole path. A directed cycle forces all its sites together.

## 2. A joint obstruction for every system of requests

Fix the requests and rows before choosing $Q$. For each blocker
whose closure stays in $A$, take the graph of **disjoint rows**
on that closure. Write $c_B$ for its component count including
isolates and $r_B=|K(B)|-c_B$. If
$$
                    \sum_B 2^{-r_B}<1,                          \tag{4}
$$
(1) holds for some bipartite installation. Indeed colour sites
by independent fair bits and take all disjoint-row edges across
the cut. Failure on $B$ requires a constant colour per component.
One may keep just one copy of each distinct inclusion-minimal
closure, since a hit also covers all supersets.

Consequently if the left side of (3) is too small, some
blocker has closure inside $A$ with $r_B\le\log_2 m$, where
$m$ is the number of distinct minimal closures. All but at most
$2\log_2 m$ of its sites have rows intersecting **every other
row in that closure**. Indeed a component of size $a\ge2$
uses $a-1\ge a/2$ units. This tests concentration even across
different compatibility components.

For example let $\rho$ bound the number of other sites whose
rows meet any one row. When every surviving closure has size
at least $\rho+2$, its disjoint-row graph has no isolates.
Then at least one such closure must have size at most
$2\log_2 m$ at a deficient price. This conclusion also applies
when all small closures have already been sent to absent sites.

## 3. A usable block criterion

Partition labels into blocks connected by compatible pair
requests. In a block one may omit a root and point every other
label towards its parent using the pair request. This costs one.
On any other block choose a cyclic ordering with all consecutive
pairs compatible, and request the next label together with
oneself. A two-point block uses the same pair twice.
Singletons may use singleton requests. Each such block now
costs zero provided the following tests hold.

* A block containing a bare neighbour of $h$ or an internal
  link edge has two sites with disjoint rows. Join them and
  call this block excluded.
* In every other block mark sites with two colours, leaving
  any number uncoloured. For each pair of these blocks joined
  by a link edge require some opposite-colour sites across
  them with disjoint rows. Join such a pair.

This is a matching on excluded blocks plus a bipartite graph
elsewhere. Every closed set meeting a cyclic block contains
all of it, proving (1). The two colours need not be a proper
colouring of the graph on blocks. In particular a block can
use one site of each colour as long as the required cross
disjointness holds. The price in (3) counts only omitted roots
and the common deletion. The cycles can also be replaced by
any strongly connected systems of requests within the blocks.


### Repeated contractions and a price across components

There is an additive version. Use any connected component
of the compatible pair graph, with one certifying row per
edge. Find a cycle on which two edges have disjoint rows.
Take all its edges as sites and join those two sites.
Contract the cycle, retaining physical requests and rows on
remaining edges, dropping loops but keeping parallel edges.
Repeat, allowing a cycle of two parallel edges. Finish with
a spanning tree on the quotient. There are no other site
adjacencies in this component.

Each independent selection of these sites is a forest on
the original labels. To see this, undo the contractions
in reverse. The selected cycle edges are a proper subset,
hence a forest. Splitting a contracted vertex and inserting
this forest cannot create a cycle. A cycle using an external
edge would give a nonempty closed trail of distinct edges
in the previous forest. Thus any nonempty selection here
already has a strict surplus. A component of size $u$ with
$k$ contractions supplies $u-1+k$ sites since each contraction
of length $l$ uses $l$ sites and removes $l-1$ vertices.

Use this rule on any components, and use §1 on all remaining
components with requests confined to them. If any contraction
or tree site is selected the strict surplus pays. Otherwise
the closed-set argument is unchanged. Consequently
$$
 |Y|+|Z|+\sum_{\rm tree\ components}(1-k)
       +\#\{\text{omitted labels in the remaining system}\}
       \ \ge\ s.                                               \tag{5}
$$
Here the sum includes each component using the contraction
rule, even with zero contractions. Extra contractions in
one component can fund missing sites elsewhere.

In particular run until no such cycle remains in each
component. Every two edges in the same two-connected block
of the quotient have intersecting physical rows. Indeed
they lie on a common cycle (subdivide the two edges and use
two internally disjoint paths between the subdivision points).
Parallel edges obey the same conclusion. And at least
$s-|Y|-|Z|+\sum_{k\ge2}(k-1)$ components must have admitted
**no** contraction. In those components try the zero-cost
rule of §3 before charging a missing root. Only components
still charged after this step can count towards that lower
bound. No disjointness is required between different
contractions, or between a contraction and a closed request.

## 4. A separation at arbitrary width

Take any triangle-free graph $L$ on $t\ge2$ vertices without
isolates. Use four copies of $L$ as the link at $h$. Block $i$
consists of the four labels $(i,a)$ for $a=0,1,2,3$. Add the
following exterior points and no further edges.

* Give each label a private leaf and each link edge a private
  common tip adjacent just to its ends.
* For every unordered pair of blocks make $t$ separate edges,
  joining all labels of the first block to the first endpoint
  and all labels of the second to the second endpoint.

Now the only triangles are those on a link edge with the hub
or its private tip. The graph is four-clique-free and every
link edge is supported away from $h$. The original cap is
exactly one plus the intrinsic exterior safe rank. All exterior
edges stay bare, so one may add $h$ to an exterior maximum.
In reverse discard $h$ if present and replace all selected
labels by their missing private leaves.

Use the full exterior neighbourhoods for singleton rows and
their unions for pairs within a block. Each such row is
independent, so all tests hold regardless of ownership.
Use the four-site cycle in each block. Colour the site
requesting coordinates $0,1$ red and the one requesting
$2,3$ blue. Across different blocks every red row misses
every blue row. Shared tips across blocks use the same
coordinate, and opposite endpoints of a block-pair
edge are distinct. Thus §3 gives order $|G|-1$ at cap
at most $C-1$, with no payments. The output actually reaches
that cap on the exterior alone.

Here is the limitation of the strict forest count in
[HubForests §4](HubForests.md), even allowing arbitrary
certifying rows and site adjacencies as there. Make fewer
than $t$ common payments. Each pair of blocks retains an
exterior bare edge with both ends present. Every request
in either block must include its corresponding endpoint
as an isolate in its row, by the bare singleton test.
Hence no request can span two blocks and all rows requesting
labels of one block intersect. All sites of a block are
therefore simultaneously independent under the disjoint-row
rule. Requiring strictly more requested labels than sites
on every nonempty independent selection loses at least one
site per nonempty block. Empty blocks already cost all four
labels. The total loss beyond the hub is at least $t$.
This also obstructs the strict label count of
[MixedHubRows](MixedHubRows.md) on its independent sites.

The example has small order relative to the Ramsey scale.
It separates recovery tests on the same graph. It does not
satisfy the extremal hypotheses. The remaining issue is to
obtain affordable requests in a first failure when even the
closures in §2 have concentrated intersections or are small.

[Finite checks](closed_requests.py) test the closure criterion,
its random-cut count and the physical family. No order search
or formal verification is used.
