# Fully sharp supports, bare-edge recovery and the cost of changing contacts

This continues [SimultaneousOwnership](SimultaneousOwnership.md) at the [joint-repair base](https://github.com/Drefetr/open-math-agents/tree/6c673c32fa0c636a110600bbd9a2e112e86d5bea/RamseyRelative/JointRepair) and [synthesis](https://github.com/Drefetr/open-math-agents/blob/0250103d10c8c8eb9f7215ce2d6e923af1f5230b/RamseyRelative/Parallel/128-synthesis/Bridge.md). The results are symbolic paper proofs.

**Outcome.** There is an exact test for arbitrary bare additions after a simultaneous deletion. The smallest incompatible pair of nonempty lists has a forced common centre and a complete bipartite graph between the leaves. Sharpness gives additional restrictions on each witness and forces two exchange paths for each pair of tips. A family in §4 defeats even arbitrary equal-order rewiring with a bounded number of old bare edges lost, allowing new triangles. A separator pays for this family. I do not exclude every fully sharp first failure.

Use a finite simple $K_4$-free graph $G$. Safe sets contain no triangle and no bare edge, where bare means in no triangle. Marks are the other edges. Assume in §§1–3 the least failing cap $C$, order $n=M(C)+1$, and globally minimum marks there among graphs of safe cap at most $C$. Write $\Delta_j=M(C)-M(C-j)$. Assume each triangle has a sharp witness, a $(C+1)$-set containing just that triangle and no bare edge. No maximality of the bare edges is assumed.

## 1. The three tops constrain the same exterior

Fix a triangle $abc$ with witness $P\cup\{a,b,c\}$. Here $|P|=C-2$ and each choice of two of the three vertices gives a top with $P$. Call $z$ outside the witness available if $P+z$ is safe in $G$.

**At most three other vertices are available.** Each is a second tip on exactly one of $ab,bc,ca$. For example if it sees $a,b$ then it misses $c$ and has distinct contacts $p_a,p_b\in P$ with triangles $zap_a,zbp_b$. At most one such vertex exists on $ab$.

Indeed $z$ must conflict with each of the three tops. If it sees at most one triangle vertex, the top omitting that vertex accepts it. Seeing all three is impossible. If it sees precisely $a,b$, both spokes are marked. The tops using $a,c$ and $b,c$ force the two stated triangles. A common contact would give a four-clique. Two available tips on $ab$ would be nonadjacent to each other and to $c$, so both could be added to $P+c$. In particular $P$ by itself blocks all but at most six vertices outside $P$, including the original triangle among those six.

There is also a constraint on variation across witnesses. Fix $ab$ and take **one witness for each tip** $x$, with remainder $P_x$. No $P_x$ includes another tip. For $x\ne y$, $P_x\ne P_y$, since otherwise $P_x+a+x+y$ is safe. On the differences of $P_x,P_y$ take a perfect matching in $G$. Such a matching exists by applying Hall to the tops $P_x+a+b,P_y+a+b$. For any two tops, a subset of one difference with too few neighbours in the other could replace those neighbours and enlarge the second top. There are no new cross conflicts since every mixed conflict needs a cross edge.

For **each** $s=a,b$ take a second matching by the same argument on the tops $P_x+s+x,P_y+s+y$. The superposition with the first matching gives an odd alternating path from $x$ to $y$, of length at least three, with interior in $P_x\triangle P_y$. The two paths can share vertices or coincide. Both use the same first matching and the same original witnesses. A cut separating $x,y$ after removing $a,b$ and all other tips must meet these interiors. In particular any subset of tip pairs whose difference sets are disjoint needs separately paid separator labels.

For a sharper version use only cross pairs occurring in an actual forbidden set within the union of the two tops, recomputing this relation for each matching. Hall still holds. Any newly introduced forbidden set in the exchange has to use a member on each side of the differences. Thus the path edges carry bare conflicts or actual triangles within the specified unions, not arbitrary independent choices of witnesses.

## 2. Exact rewiring after a deletion

Take any fixed collection of edges to erase, including at least one mark, and call the result $H$. This can include old bare edges. Recompute all statuses. Let $\mathcal A$ be the intrinsically safe $(C+1)$-sets of $H$. For each $A\in\mathcal A$ put
$$
 L_A=\{xy\subseteq A:xy\notin E(H),\ N_H(x)\cap N_H(y)=\varnothing\}.
$$
A member is a pair of distinct vertices. Test one simultaneous set $F$ of added pairs by the following rules.

1. Hit every $L_A$.
2. Do not use $xy,xz$ together if $yz\in E(H)$.
3. Do not use all three sides of a triangle.

Use only pairs in the union of the lists. These conditions are necessary and sufficient for a cap-preserving extension by new bare edges. A triangle with one new edge is excluded by its list, with two by rule 2 and with three by rule 3. Hence all old statuses in $H$ are unchanged and each new edge is bare. Hitting the lists destroys every excess. Conversely any solution by bare edges can discard additions outside the lists, since they kill no excess under consideration. The result is an equal-order strict reduction in marks. The same proof works on a paid intermediate host at any target cap, using its target-plus-one sets and checking total marks or order as in [Selection §2](Selection.md).

**Connection to sharpness.** For $H=G-ab$ every excess contains $a,b$ and at least one tip, and dropping either endpoint gives an original top. The witness $P_x+a+b+x$ survives this deletion exactly when each of $ax,bx$ has another tip. Indeed no other selected edge can lose its witness from deleting $ab$, since no other tip of $ab$ was selected. A sharp witness at a weak side must not be counted automatically. Lists also have to include surviving excesses with multiple tips.

### The first obstruction beyond a single empty list

In a first failure fix an inclusion-minimal subfamily of the indexed demands with no solution. Write $m$ for its size. For each $A$ there is a compatible choice $F_A$ of at most $m-1$ edges meeting the other demands, keeping one representative per demand. No member has both ends in $A$, since it would hit $L_A$. Every member of $L_A$ must form a triangle upon addition to $H+F_A$. Thus
$$
 \tau(L_A)\le |A\cap V(F_A)|\le m-1,                             \tag{3}
$$
where $\tau$ denotes the vertex-cover number on the pairs. In particular at least $C+2-m$ vertices of $A$ are pairwise at distance at most two in $H$. This bound uses at most **one** vertex per representative. Every free pair $xy$ in $A$ has a common neighbour outside $A$ in $H+F_A$, using at least one edge of $F_A$. Indeed a new edge entirely within $A$ is unavailable to $F_A$.

* At $m=1$ the excess is already pairwise within distance two.
* At $m=2$ with lists on $A,B$, every pair from one list is incompatible with every pair from the other. Neither list has an edge inside $A\cap B$, since it would solve both demands. Each pair must therefore meet the intersection in exactly one endpoint, and this must be the same vertex $z$ for all pairs of both lists. The leaves lie respectively in $A-B$ and $B-A$ and are completely joined across in $H$. Conversely that pattern obstructs the two demands.
* For larger $m$, the representatives in (3) must obstruct **all** free pairs of $A$ at once. A matching of size $d$ in any list of the core forces at least $d+1$ demands. A family admitting a choice of vertex-disjoint representatives always repairs, but vertex-disjointness is not required.

For clarity on the leaf sets, $K_4$ exclusion alone gives that **at least one** leaf set is independent. If one contains an edge then the other cannot contain an edge, since together they would make a four-clique. No independence of both leaf sets is needed in the characterization.

The order test is independent of (3). For any safe $I$ in the original graph, delete $I$ and all exterior contacts needed to restore it. In particular deleting $N_G[I]$ always works, forcing $|N_G[I]|\ge1+\Delta_{|I|}$ for $I\ne\varnothing$. One can use the tighter component and boundary tests of [SimultaneousOwnership §4](SimultaneousOwnership.md) on the very same labels.

## 3. Paid changes and a separator that excludes concentrated protection

Let $m_0$ be the original mark count. Suppose an equal-order edit deletes at most $d$ original bare edges and produces fewer than $m_0$ marks. For an original nonedge $xy$, let $g(x,y)$ count common neighbours joined to **both** ends by original bare edges. If $xy$ is installed, at least $g(x,y)-d$ such two-edge paths survive. When this is positive, the installed edge and both spokes of every surviving path are marked. Consequently
$$
 g(x,y)\ge d+\lceil(m_0-1)/2\rceil
 \quad\Longrightarrow\quad xy\text{ cannot be installed}            \tag{4}
$$
for $m_0\ge3$. This includes edits that add triangles or change old marks anywhere else. The counts in (4) are for one pair. One may not sum these mark debits across pairs without accounting for overlaps.

There is an opposing separator bound. Suppose an independent set $I$ has its entire neighbourhood in $Q$. Deleting $I\cup Q$ pays whenever
$$
 |Q|\le\Delta_{|I|}-|I| .
$$
In particular if a set $Q$ of common neighbours protecting a pair is complete to an independent $I$ with no other contacts, it has to satisfy this test as well as the mark budget. More generally a tuple of selections in disjoint exterior components must pay the union price in [SimultaneousOwnership (7)](SimultaneousOwnership.md). The actual neighbourhoods matter. A large common-neighbour count alone does not furnish a cheap separator.

## 4. Arbitrarily many old bare edges may need to change

**Theorem.** For every integer $d\ge0$ there exists a fully sharp graph with no partial signing for which every $K_4$-free equal-order, cap-preserving strict mark reduction must delete **more than $d$** original bare edges. These examples have an affordable return.

Start with the graph $G_0$ of [SimultaneousOwnership §5](SimultaneousOwnership.md), using any edge-minimal $K_4$-free graph $J$ unsignable for triangles and the private length-three paths on its nonedges. The cited section gives the existence input and proof. Write $l$ for the number of paths, $c_0=l+2$ and $m_0=|E(J)|$. Each triangle of $J$ has a witness made of its three vertices and one internal vertex of each path. There are no other triangles. Every nonempty deletion from $J$ damages a triangle none of whose sides becomes bare in the remaining core. Otherwise the deleted sides and the newly bare sides would give a partial signing.

For each nonedge $xy$ of $G_0$ put $d+m_0$ fresh vertices adjacent to $x,y$. Let $Q$ be the union of these new vertices and $q=|Q|$. Introduce another $q$ fresh vertices $I$. Join $I$ completely to $Q$, and add no other edges. Both groups are independent. No new triangle is created, since each new neighbourhood on the old graph is a nonedge and $I$ has no old neighbour. All new edges are bare.

The new cap is $C'=c_0+q$. At most one group can be used, and every old safe set accepts all of $I$. Every triangle is still sharp, with witness obtained by adjoining $I$ to its old witness. The marked graph is unchanged.

Consider any proposed output on these labels with at most $d$ original bare deletions and fewer than $m_0$ marks. No original nonedge within $V(G_0)\cup I$ can become an edge.

* For two old vertices use their own group of $d+m_0$ common neighbours.
* For $i\in I$ and an old vertex $x$, use any nonedge of $G_0$ incident to $x$. Every old vertex has one. Each path vertex has degree two. For a core vertex even the two internal vertices of any one path cannot both be neighbours.
* Two vertices of $I$ share all of $Q$.

In all three cases (4) applies. Within $J$ some edge must be absent, since otherwise every original mark still belongs to an original triangle. In the resulting core subgraph choose a damaged triangle with no newly bare side. Its surviving sides have witnesses **in the remaining core**, so no exterior changes can make them bare. The enlarged sharp witness of this triangle is now safe. It has no other triangle to start with, it acquired no internal edge, and all its surviving internal edges are marked. Its size $C'+1$ contradicts the proposed cap. This argument allows arbitrary changes outside the witness, including new triangle witnesses, and arbitrary relabelling by identifying the output with the input vertex set before counting deletions.

**Recovery.** Remove $I\cup Q$ and return all of $I$. Here $D=q$, $P=2q$. The [ordinary four-point gain](../111-synthesis/Bridge.md) iterated from $c_0\ge3$ gives $\Delta_q(C')\ge4q$. Thus the same construction cannot be a first failure. One can also realize strict descent by replacing the entire graph with a triangle-free graph at its cap. To see the order directly, $G_0$ has $|J|+2l$ vertices, where $|J|$ denotes vertex count. Every core vertex has a nonneighbour in $G_0$, so $2q\ge |J|$. Hence $|J|+2l+2q\le4q+2l$ and $M(c_0)\ge2l$ by a matching. The lower bound on bare deletions therefore does not rely on nonexistence of a repair.

## 5. First surviving configuration

A hypothetical fully sharp first failure must satisfy the three-top and paired-path conditions of §1. After every erasure including a mark, even if some bare contacts are deliberately opened, it needs an obstruction to the single simultaneous choice in §2. The first possibility is a surviving excess entirely within distance two. If that fails the first two-list obstruction has the common-centre form above. These conditions refer to the graph **after** the chosen deletions.

The family in §4 realizes the distance-two obstruction after deleting one core edge, with many surviving paths for every old nonedge in the enlarged sharp witness. It fails the separator price. The unresolved case is simultaneous obstruction with all separator prices paid. A bounded number of old bare changes cannot give a universal local lemma on fully sharp unsignable graphs alone. A proof for first failures could still use the order assumption to force a cheaper boundary, or make unbounded changes to the old bare graph. Neither implication is established here.
