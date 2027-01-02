# Paying for the hub by a forest of pairs

The control in [HubReuse](HubReuse.md) passes every rooted-tree
test at its designated hub. There is a second tree test in the
**opposite direction**. A connected graph of compatible pairs
on the hub neighbours already gives a smaller-cap reduction
at first-failure order. It does not need disjoint rows, even on
pairs with disjoint ends. It constructs its own returns.

The same argument works for every hub, in particular the one
fixed in [TopComponents](TopComponents.md). No change of
extremizer is involved.

## 1. The two sides of the opening

Take a four-clique-free graph $G$ of safe cap $C$ and a hub $h$.
Safety excludes triangles and bare edges (edges without a tip).
Put $X=N_G(h)$, $d=|X|$, $H=G-N_G[h]$ and $c=C-1$. The
whole of $X$ is originally safe, since all its edges have tip
$h$ and a triangle would give a four-clique. It need not be
independent. Any originally safe subset of $H$ can take $h$.

At maximum order $n=L(C)=M(C)+e$ at the least failure, write
$M(c)$ for maximum triangle-free order at independence bound
$c$. The slack for this opening is
$$
 k=M(c)-|H|=d+1-\Delta_1(C)-e,\qquad
 \Delta_1(C)=M(C)-M(C-1).
$$
We have $k\ge0$ by smaller-cap comparison. Delete any further
$Y\subseteq V(H)$ and put $W=V(H)-Y$. Keep $G[W]$.

Choose active labels $P\subseteq X$. For every triangle $ijv$
with $i,j\in P$ and $v\in W$ assign $v$ to one of $i,j$
for that triangle. This is a simultaneous choice, arbitrary
before the test. At $i$ require the following blockers to be
absent when returning $i$:

* each singleton in $W$ bare-adjacent to $i$ in $G$,
* each singleton assigned to $i$,
* every pair in $W$ forming a triangle with $i$ in $G$.

For any originally safe $T\subseteq W$ all labels whose
blockers are absent return together. A forbidden clique meeting
both sides would contradict one of the tests.

A site may request any set of labels. Give it a row $R\subseteq W$
safe in **$G$**. It sees exactly this row in $W$. A passing
$T$ misses the isolates of $G[R]$ and contains no edge of
$G[R]$. Require that every originally safe passing $T$ avoids
every blocker of each requested label. This is a local test.
Check each singleton and each originally safe blocker pair
itself, since passing is hereditary. A pair bare in $G$ can
be ignored. In particular a singleton must be an isolate of
the row. One may restrict the menu to rows one knows how to find.

## 2. The component bound

Join $i,j$ in a graph $D$ on $P$ when a site can request
both. Count isolated vertices in $\kappa(D)$, the number of
connected components. Then
$$
               L(c)\ge |H|-|Y|+|P|-\kappa(D).                  \tag{1}
$$

Take a spanning forest and install one site with its own row
for each forest edge. No sites are adjacent. Every new triangle
uses one site and an edge already supported in $G$. Hence the
output has no four-clique and every safe selection has originally
safe exterior part $T$. Each selected site's row passes, even
when another row restored support for an edge of $W$.

With no sites selected, return $h$ in $G$, giving $|T|\le c$.
Any $j>0$ selected forest edges have at least $j+1$ distinct
ends. Return all these ends to this same $T$ in $G$. This gives
$|T|+j+1\le C$ and proves (1). In the second case $h$ is not
needed, even when its neighbours include both ends of a link edge.

Consequently at the least failure, for **every** choice of
payment, active set, and ownership,
$$
       \boxed{\quad |X-P|+|Y|+\kappa(D)\ge\Delta_1(C)+e-1.\quad}    \tag{2}
$$
For example with all labels active and no further deletion, a
connected $D$ would lose just two vertices in dropping the cap.
Since $\Delta_1(C)\ge2$ by disjoint union with an edge and
$e\ge1$, this contradicts smaller-cap order.

**Producing expensive rows.** If a connected subtree on $b+1$
labels uses rows whose union $I$ is independent, then $I$ has
avoidance deficit at least $b$ in $G[W]$ at cap $c$. Indeed
every intrinsically safe selection avoiding $I$ passes all
these rows and can return the $b+1$ labels. Thus one can
supply the rows of [OverlapPlacement §3](OverlapPlacement.md)
at any depth reached by these subtrees. Formula (1) also
works when their union fails independence or the rows coincide.
No separate assumption about the existence of an expensive
independent row enters (2).

## 3. A test using just the exterior contacts

Here is a sufficient rule that requires no row search. Write
$R_i=N_G(i)\cap W$. On $X$ put an edge $ij$ in $B$ if $ij$
is a link edge and some common neighbour $v\in W$ is nonisolated
in **both** $G[R_i]$ and $G[R_j]$. Remove a vertex cover $Z$
of $B$ from consideration as labels. For every remaining
two-label triangle an endpoint at which its tip is isolated
exists. Assign the tip there.

On $P=X-Z$ join $i,j$ in $D_0$ if no edge of $G[W]$ runs
between $R_i$ and $R_j$. This means no three-step path
$i,u,v,j$ through $W$. A two-step path is allowed, even
arbitrarily many of them. Then $R_i\cup R_j$ is a valid row.
Each individual row is originally safe with all required
singletons isolated. There are no cross edges, so shared
points are isolated and all those properties persist. Every
required pair is an edge in the row.

It follows for every $Y$ and every such $Z$ that
$$
               |Y|+|Z|+\kappa(D_0)\ge\Delta_1(C)+e-1.           \tag{3}
$$
In particular the graph of three-step paths contains **all**
pairs across the resulting components. Every such path closes
through $h$ to a five-cycle, possibly with chords. The cost
of $Z$ is only a loss of labels. Those points were already
outside the remainder. A vertex of $Y$ is paid just once even
when it clears many two-label triangles and many paths.

### A common price at every specified first step

Fix any $x\in X$. On the physical vertices of $H$ and the
labels $X-\{x\}$ put the following records, before deletion.

* Use $\{u,v\}$ for every path $x,u,v,j$ through $H$ with
  $j\in X-\{x\}$.
* For every link edge $ij$ not incident to $x$, take each
  common exterior tip $v$ and neighbours $u,w$ of $v$ in
  $N_H(i),N_H(j)$ respectively (here these denote contacts
  into $H$). Use $\{i,j,v,u,w\}$. The two neighbours differ
  by four-clique exclusion.

Every common transversal costs at least
$$
                          \Delta_1(C)+e-2 .                      \tag{4}
$$
Indeed pay its exterior part as $Y$ and its label part as
$Z$. After the first records are cleared no edge of $B$ can
touch $x$. A common tip nonisolated at $x$ alone would
already give a listed path. The second records cover the
rest of $B$, and $D_0$ contains the full star on surviving
labels. Apply (3). Thus even a maximal disjoint packing
has at least $\lceil(\Delta_1(C)+e-2)/5\rceil$ records.
Disjointness is on the listed points, so the first type can
reuse its terminal label. This alternative charges actual
triangles with both nonisolation witnesses, rather than
charging every pair of labels sharing a point.

If the initial $B$ is empty, the first records alone have
cover number at least the bill, and at least half the bill
in disjoint interiors. When no $x$-contact is shared with
another label, their graph is bipartite across $R_x$ and its
complement and the full bill holds for a matching.

### Keeping the difficult link edges

There is a second way to pay the star bill. Fix $x$, clear
its three-step paths as above with exterior deletion $Y$, and
discard $Z\subseteq X-\{x\}$. Recompute all rows on $W$.
Put $P=X-(Z\cup\{x\})$. Assume

1. No point in $R_x$ was bare-adjacent to $x$ in $G$.
2. $G[R_x]$ is bipartite. Choose a bipartite graph $L$
   inside $G[P]$ containing $B[P]$.
3. No edge $ij$ of $L$ has a common contact in
   $R_i\cap R_j\cap R_x$.
4. For each omitted link edge $ij$ in $G[P]-E(L)$ and
   $v\in R_i\cap R_j$, at least one end $l\in\{i,j\}$
   has $v$ isolated in $G[R_l]$ and no neighbour in $L$
   seeing $v$.

Keeping the entire link on $P$ makes condition 4 vacuous.
The last qualification in 4 matters for partial retention,
since a different retained link edge could restore a tip.

Then **$|Y|+|Z|\ge\Delta_1(C)+e-2$** without covering
$B[P]$ by deleted labels. Keep one vertex for each $i\in P$,
seeing $R_i$, and keep exactly $L$ between them. Two-colour
$L$. Give each vertex also the corresponding shore of the
nonisolated part of $G[R_x]$. These extra contacts are bare.
Indeed each shore is independent, adjacent labels use opposite
shores, and no nonisolated point of $R_x$ is shared with another
label or adjacent to another label's exterior row, by the path
test. All triangles are therefore original.

Every output safe selection is safe in $G$. Omitted edges were
marked by $h$. A triangle using an omitted edge and an exterior
point cannot be selected since condition 4 makes one of its
contacts bare. No triangle lies entirely in the link.

If no label occurs, return $h$. Otherwise return $x$.
A blocking pair inside $R_x$ meets the extra shore of any
selected label. A blocking triangle through $x,i,v$ with
$i$ selected would use $v\in R_x\cap R_i$, isolated in
$R_i$ by path clearance and with no retained supporting
label by condition 3. Thus $iv$ is bare. There is no
triangle among three link vertices. This proves the cap
drop with $d-1-|Z|$ old labels retained.

For an unbounded separation take $hx$ and an exterior edge
$pq$ forming a triangle with $x$. Add any number $r$ of
disjoint modules, each with a link edge $ij$ at $h$ and three
exterior vertices $v,u,w$. Put in triangles $ijv,iuv,jwv$
and no other edges. This is four-clique-free by inspection
of the listed triangles. The $x$-row is anticomplete to all
other rows. Each module has one edge of $B$ and a separate
five-point record in (4). Thus the record-cover construction
at this $x$ pays exactly $r$. Keeping all those edges costs
zero, with $p,q$ as the two shores. This compares installations
on the same graph, without assuming extremal order.

### Reuse and the earlier control

In the pentagon family of [HubReuse §4](HubReuse.md), the
exterior is independent, hence $B$ is empty and $D_0$ is
complete, despite the shared contacts. That structure now
fails (3) at first-failure order for every cap. In the actual
control the output has order $2c-1$ and cap at most $c$,
quite consistent with Ramsey order.

More generally, take a hub with any triangle-free link on
$d\ge2$ points and an independent exterior of $d$ points,
each joined to **all** link points, with no other edges.
Here the cap can exceed $d+1$ when the link has edges because
the contacts then gain support. Regardless of that slack, every
full pair row is the identical exterior. The forest gives $d-1$
sites on this one row. Even restricting the contact domain to
one point shared by all the labels works in the variant with
a single exterior point. The forest argument uses the number
of distinct returned labels, never a count of distinct rows.

## 4. Reusing components in a larger template

One can take strictly more than the forest rank. Use a graph
of requested pairs with a triangle-free graph $Q$ on its
edges as sites, requiring disjoint rows only across edges of
$Q$. Require each cycle of the pair graph to contain two
edges adjacent in $Q$. Then every independent set of sites
is a forest. Site edges stay bare by triangle-freeness and
disjointness, and none changes any contact support. The proof
of (1) gives $|Q|$ sites instead of
the forest rank. In particular the no-selection case and
the loss of one rank are unchanged.

For a bipartite four-cycle-free pair graph with disjoint rows
on disjoint pairs, the following explicit $Q$ works. Order
one shore, and order the edges in blocks by that shore.
Join two disjoint edges if a third edge joining their endpoints
precedes both. In a triangle of $Q$ write the three edges
as $x_i y_i$ in increasing block order. Then $x_1y_2,x_1y_3$
and $x_2y_3$ must all be present. Together with $x_2y_2$
this makes a forbidden four-cycle. Every cycle is covered
since the two neighbours of its earliest edge are disjoint
and joined in $Q$. This uses only the pair sites, strengthening
the ordinary expansion in [FewPairs](FewPairs.md) by one
when the singleton sites are omitted.

There is also an additive form. Start with **any** forest
of compatible pairs, counting isolated labels as components.
Keep its sites with no edges to another triangle-free template. Let
its sites request labels from the forest components, using
actual rows from Section 1 disjoint across template edges.
Require every nonempty independent selection of $j$ extra
sites to request labels in at least $j+1$ distinct components.
In a component hit by those requests the selected forest
edges plus the requested labels use at least one more label
than the number of selected forest edges there. Summing proves
the same strict bound on distinct ends and hence the cap drop.
The additional sites may choose different representatives of
a component and may overlap the forest rows arbitrarily.

For example take a triangle-free Ramsey graph of order $M(b)$
and independence $b$. Reserve $b$ independent anchors, mapping
them to separate components. Properly colour the remaining
sites, assigning one further distinct component per colour.
Request the adjacent anchors' components and the colour
component. Any independent set of $j$ sites sees at least
$j$ anchors by adjoining all unseen anchors. It also requests
a colour component. Adjacent sites have disjoint component
requests. If the indicated rows exist with disjointness on
template edges, its forest component count must be at least
$\Delta_1(C)+e-1-|X-P|-|Y|+M(b)-b$. The template is chosen
once for all selections. Here the starting forest may need
to be smaller than a spanning forest of the full compatibility
graph, since a request across components itself certifies
compatible pairs between them.

The [checks](hub_forests.py) exercise the construction and
the cycle rule. What remains is an existence question about
the original graph. A large cover of $B$, or many mutually
separated compatibility components with three-step paths
between them, can still pay the bound. The universal hub tree
does not by itself exclude either payment.
