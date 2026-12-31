# Rooted paths through distinct contacts

**Theorem.** In any graph attaining maximum order at its safe cap, choose **any independent set** and designate any member as root. There is a spanning tree on these labels realized in the graph by paths with pairwise disjoint interiors outside the labels.

* A tree edge away from the root uses two steps, through a point **outside the root neighbourhood**.
* A tree edge incident to the root uses two or three steps.

In particular if no two nonroot labels have a common neighbour outside the root neighbourhood, there is a simultaneous fan from the root to all of them. This holds for marked and unmarked labels without a compatibility hypothesis. Even in diameter two it matters that a neighbour spent on one path is unavailable for any other path.

At order $L(C)-k$ the same rule gives a forest missing at most $k$ edges from a tree. Section 2 gives an exact formula for that shortage as a maximum over cuts. The proof uses the [single hub construction](CrossSites.md) to pay for each cut, then shows how **one choice of paths** meets all the capacity constraints. No separate supply of far vertices is assumed.

## 1. Routing model and obstruction choices

Let $H$ be four-clique-free of safe rank at most $C$, with $k=L(C)-|H|$ as in [DistanceRecovery](DistanceRecovery.md). Safety excludes triangles and edges with no triangle. The order is maximized before any secondary choices. There is no assumption that the excess over Ramsey order equals one.

Write the independent labels as $\{o\}\cup P$ with root $o$. Put $X=N(o)$. Use the following colours $y$, each with a nonempty set $S_y\subseteq P$ and a set $A_y\subseteq X$ of possible first steps.

1. Each physical point $y\in N(P)-X$ gives $S_y=N(y)\cap P$ and initially $A_y=N(y)\cap X$.
2. For every $x\in X$ and $p\in P$ adjacent to $x$ add a separate formal colour with $S_y=\{p\}$ and $A_y=\{x\}$.

A colour may be used once. It can connect two members of $S_y$ through $y$, or connect $o$ to one member via a chosen $x\in A_y$ and then $y$. A formal colour permits only the latter connection, directly through $x$ without a second internal vertex. Each $x$ may be used only once across **all** colours. Thus these rules give exactly the paths in the theorem with the stated disjointness.

**Optional restriction.** For each $p\in P$ consider $X$ and $N(p)$ with their common points removed from both. Inside their union list all original bare edges, triangles and edges incident to an original bare neighbour of the corresponding label ($o$ on the first side, $p$ on the second). Each record straddles the sides since an individual neighbourhood is safe and its bare neighbours are isolated there. For each record choose any one crossing edge $xy$ of that record, $x\in X$. Retain in the physical lists $A_y$ only the links chosen somewhere. Keep the formal lists unchanged. The theorem holds for **every** such projection fixed before routing. A retained link may serve any label in $S_y$, even when a different label supplied its record.

## 2. The exact cut formula

The following combinatorial argument works for arbitrary finite lists of the indicated types. A subpartition $\mathcal B$ consists of disjoint nonempty blocks of $P$, possibly leaving some labels uncovered. These leftover labels are in the root part. Choose $Z\subseteq X$. A colour pays if it touches a block $B$ and either
$$
              S_y-B\ne\varnothing\qquad\text{or}\qquad A_y-Z\ne\varnothing.
$$
Count a paying colour only once, writing $q(\mathcal B,Z)$ for the count. If $f$ is the maximum size of a routable forest, then
$$
 \boxed{|P|-f=\max_{\mathcal B,Z}
           \big(|\mathcal B|-|Z|-q(\mathcal B,Z)\big).}               \tag{1}
$$
The empty test gives zero. A forest missing $d$ edges needs at least $|\mathcal B|-d$ edges across the indicated partition, by counting edges within parts. Each crossing edge uses a paying colour or one of the $|Z|$ first steps. This proves one inequality.

### Reducing the first-step lists

Let $d$ be the right side. Thin the incidences $x\in A_y$ to an inclusion-minimal family satisfying
$$
                q(\mathcal B,Z)+|Z|+d\ge|\mathcal B|                 \tag{2}
$$
for every test. The sets $S_y$ stay fixed. We claim each $x$ now belongs to at most one list.

Call a test tight when equality holds. Two tight tests have a tight union defined as follows. Take the bipartite intersection graph on their blocks, retaining isolated blocks and keeping the two copies of any identical block. In the union test take the union of the blocks in each connected component and use $Z_1\cup Z_2$. In a second test take the nonempty pairwise intersections as blocks and use $Z_1\cap Z_2$. Both are subpartitions. The total new block count is the number of components plus the number of edges, at least the number of original blocks.

For each colour the total new payment is at most its old payment. A payment in the union requires an old payment, since a touched old block lies inside the union block and a surviving first step survives both deletions. A payment at an intersection also requires an old payment, since leaving the intersection leaves at least one constituent block and a first step surviving the intersection deletion survives on at least one side. If both new tests charge, the colour touches blocks of both old tests at their intersection. Nonpayment in either old test would confine its entire $S_y$ to that old block and all first steps to that old deletion, precluding payment in the union. This verifies the inequality also for double payment. Adding (2) for the new tests now forces both tight, by modularity of the deletion sizes.

Each retained incidence $x\in A_y$ has a tight test that would fail on removing that incidence. Here $x\notin Z$, the whole $S_y$ lies inside a nonroot block and $A_y-Z=\{x\}$. Suppose two different colours required the same $x$. Take the tight union of their two tests. Each of the two sets $S_y$ still lies in a nonroot block, and each still has just $x$ available. Adding $x$ to the union deletion loses at least two payments for a cost of one, contradicting (2). This proves the claim. Retaining isolated blocks in the union is essential to this argument.

### Finishing with distinct colours

For each colour draw all pairs in $S_y$ and also all edges from $o$ to $S_y$ if the thinned list is nonempty. Give these edges that colour, allowing parallel edges. By (2) with $Z=\varnothing$, every partition into $r$ parts has at least $r-1-d$ crossing colours. Add $d$ common dummy colours on all pairs. The [rainbow spanning tree argument](TreeContacts.md#3-one-spanning-tree-of-distinct-witnesses) now gives a tree with distinct colours. Drop dummy edges. Each remaining root edge may use any available first step of its colour since no first step belongs to two lists. This gives $f\ge |P|-d$ and proves (1).

## 3. Why maximum order pays the cuts

Fix a test before thinning, with the original or projected lists of section 1. Delete $Z$, every paying physical point, and the first step of every paying formal colour. Call their union $D$, of size at most $|Z|+q$. Choose one representative per block.

The surviving neighbourhoods of the representatives and the root are pairwise disjoint. A shared root neighbour would have been removed by $Z$ or a formal payment. A point outside $X$ shared across two blocks would itself have paid. For each representative its neighbourhood union with the root neighbourhood is now legal with statuses frozen in $H$. Indeed any remaining listed obstruction would retain its chosen crossing link $xy$. Since $x\notin Z$ and $y$ sees a representative, $y$ would have paid. The same proof works with all links kept.

For clarity, keep the root and the representatives in $H-D$. Join each representative to the root and add a site on the trimmed union of their two neighbourhoods, joined also to every other representative. All added edges among root, representatives and sites are bare by disjointness and bipartiteness. Each site row is triangle-free and cannot give a tip to an originally bare edge. This excludes four-cliques and preserves original safety on the selected old points.

A selected site allows its own representative and the root to be returned to the exterior. The original bare neighbours were excluded by bare site edges and no selected pair can form a link edge at either request. If several sites occur all representatives are absent, so return the corresponding representatives together. With just one site return its representative if missing, and otherwise the root, absent by the new root edge. All returns preserve safety in $H$. The order gain before deletion is $|\mathcal B|$, hence
$$
               |\mathcal B|\le k+|D|\le k+|Z|+q.
$$
Equation (1) finishes the theorem.

## 4. Consequences and limits

* Delete any $k$ vertices from a maximum-order graph and recompute intrinsically. Every independent set in that remainder admits the stated forest with at most $k+1$ components. Paths avoid all deleted points.
* Take any root $o$. In $H-N[o]$ take $p$ points at pairwise distance at least three **in that induced subgraph**. There is no physical colour with two of them in its list $S_y$. Hence the forest is a fan to at least $p-k$ distinct points, using distinct first steps at $o$. In particular this packing number is at most $\deg_H(o)+k$, even if all points share a neighbour in $H$.
* If an independent set has $p$ members at mutual distances at least three, every vertex outside it and anticomplete to it sends at least $p-k$ internally disjoint paths of length three to distinct members, provided its distances to them are also at least three. In particular this counts distinct first **and** second steps.
* At maximum order with marks minimized, if the labels are all unmarked the tree can avoid any one prescribed marked point $v$. Apply the cut argument with $v$ removed first, using the remaining lists. A shortage would give a gain of at least one before paying for $v$. Equality restores order with fewer marks, since every row used is independent and $v$ lost an incident mark. For projected lists the original projection still hits each surviving obstruction with statuses frozen in $H$. This argument allows a different tree for each omission.
* Diameter three alone does not give this. Take $p\ge2$ triangles sharing only a common vertex $x$ and attach a leaf $o$ to $x$. Choose one vertex from each triangle together with $o$. All the other labels have only $x$ as common neighbour with each other, and $o$ has degree one. The allowed forest has just one edge. In the hub construction deleting $x$ gains $p-1$ net vertices. The graph is below maximum order.

The graph need not be an induced subdivision. Different choices of root can use different paths. It remains open whether the constraints for all independent sets and roots rule out a maximum-order counterexample. [Checks](rooted_paths.py) compare (1) before and after thinning with direct forest optimization. The theorem is a paper proof.
