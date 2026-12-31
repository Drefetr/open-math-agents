# Reattaching vertices while retaining triangles

**Result.** There is a simultaneous smaller-cap test in which each new vertex may retain triangles. When the boundary vertices have no neighbours among the returned roots the test always starts. In that case Ramsey order forces a cover lower bound on triples consisting of a site and a pair with a root tip. Every charged site has an odd cycle in its retained neighbourhood and private excess selections for both contacts of each charged pair. The same conclusions hold under a weaker hypothesis below.

## 1. Separate the excess selections

Use the [universal return partition](TightBoundary.md#1-the-actual-partition) in one first failure. The graph $G$ is four-clique-free of order $M(C)+1$, where $M(c)=R(3,c+1)-1$. A safe selection avoids triangles and bare edges (edges with no triangle), evaluated in the indicated graph. Its maximum size in $G$ is $C$. At every smaller cap $k$ the order of any four-clique-free graph of safe rank at most $k$ is at most $M(k)$.

The independent roots $A$ have size $C-k$ with $0<k<C$. Every intrinsically safe selection of $G[W]$ takes back $A$ in $G$. In particular no edge from $A$ to $W$ is originally bare and every edge within $W$ with a tip in $A$ is bare in $G[W]$. Call the latter pairs **targets**, forming a fixed list $B$. Put $\ell=M(k)-|W|\ge0$.

Take any independent $U$ outside $A\cup W$ with no original bare edge to $A$. Allow a preliminary deletion $X\subseteq W$, and put $P=W-X$. Start with $G[P]$ and add the vertices of $U$ as sites, retaining any subset of their original contacts to $P$. Write $J_z$ for the row retained at $z$ and $H$ for this graph. All tests use intrinsic safety in the current output.

Call the rows sufficient if every safe $(k+1)$-set of $H$ contains a target. A set avoiding targets with no sites could never violate this requirement. Its old vertices are originally safe (intrinsic safety in a subgraph obtained by deleting vertices and site contacts suffices on the old part, since all old edges remain), and they take $A$ by target avoidance.

**Starting the test.** If $U$ is anticomplete to $A$, full rows suffice by putting $A$ back. More generally, set $L_z=G[N_G(z)\cap P]$, and let $F_z$ consist of original bare neighbours in $P$ and points $x\in P$ with a triangle $zxi$ for $i\in A$. The following two local obstructions are sufficient to screen out before starting.

* An edge within $F_z$.
* An edge $xy$ of $L_z$ disjoint from $F_z$, with $x$ adjacent to some $f\in F_z$, and with a tip in $P\cup(U-\{z\})$.

If both are absent for all sites, retain $F_z$ and all link vertices outside its closed neighbourhood. Every point of $F_z$ is isolated in the row, so a selected site avoids these points. A safe target-free excess would now take back $A$ unless an original triangle $zxy$ was lost with all three vertices selected. Indeed the only lost original bare contacts were excluded by the rows, and triangles with a root were excluded by the targets and the rows. Such a triangle has an endpoint $x$ adjacent to $F_z$, and $xy$ must still have a tip other than $z$ in the output. This gives the second obstruction.

## 2. The joint cover price

Whenever sufficient rows exist, choose **one inclusion-minimal** family of retained contacts with that property. For every target $xy$ and every $z$ with $x,y\in J_z$ record $\{z,x,y\}$ in $\mathcal B$. Then
$$
                 \tau(\mathcal B)\ \ge\ |U|-\ell-|X|.                 \tag{1}
$$
The cover can mix old vertices and sites. Indeed delete any cover from $H$. Every intrinsic safe excess remaining would still be safe before that vertex deletion, hence contain a target. Its old edge has no old tip, and every possible retained site tip was hit if both endpoints survived. This makes the edge bare, a contradiction. The smaller-cap order bound gives (1).

In particular at least $|U|-\ell-|X|$ distinct sites must sponsor targets. A maximal disjoint family contains at least a third that many triples. More precisely after **any** deletion of fewer than the right side there is an actual safe excess in the induced output, containing a target supported by a surviving site outside the selection. The selections may vary with the deletion. For $U$ anticomplete to $A$ all these conclusions are unconditional. For general $U$ one may first discard sites displaying either obstruction in section 1, charging one per discarded site. The second test only gets easier as sites are discarded.

## 3. What each charged contact forces

For each retained $zx$ there is a target-free $(k+1)$-set $S_{zx}$ safe in $H-zx$ and unsafe in $H$, by minimality. The only lost forbidden sets are the edge itself if bare, or triangles through it. Thus $z,x\in S_{zx}$. When $x$ is nonisolated in $G[J_z]$, some $w\in J_z$ satisfies
$$
          z,x,w\in S_{zx},\qquad xw\in E(G).
$$
Both $xw$ and $zw$ have tips in $H-zx$ outside this selection. In particular $w$ has another neighbour in $J_z$, and $xw$ is a nontarget supported by an old vertex or another site. This uses actual safety after deleting the contact, including newly bare edges.

For **every** recorded $zxy$ apply this twice. There are edges $wx,xy,yv$ in the row, where the outside two edges are nontargets with surviving supports. The two private selections are distinct since neither can contain $xy$. The four points are distinct and $wy,xv$ are absent by triangle-freeness of the link. The closing edge $wv$ is allowed. With just one site, the two private selections minus $z$ are intrinsic $k$-tops of $G[P]$. Indeed any old pair supported only by the site would form a selected triangle. These tops take $A$ in the original graph.

There is also a simultaneous restriction on every nontrivial component $D$ of $G[J_z]$. Mark for this paragraph the nontarget edges of $D$ having a tip in $H$ other than $z$. **No independent subset of $D$ meets all these edges.** Otherwise keep just that subset in this component of the row. The retained contacts there become bare. A newly safe target-free excess must have used a lost triangle $zxy$, since all dropped contacts were supported. Its pair $xy$ still needs a tip and hence was among the edges to be met. The retained bare contact prevents this. At least one contact was dropped, contradicting minimality.

Consequently every such component is nonbipartite. For a computational test require opposite bits on the indicated edges and forbid two ones on every edge of $D$. A solution would be the excluded independent subset. This test allows all other site tips, even ones that do not support a triangle in any particular private selection.

## 4. Scope and control

At $\ell=0$ an anticomplete singleton site must therefore see a root-supported pair between two internally supported nontarget edges in one nonbipartite retained component. This rules out, for instance, a triangle-free remainder whenever such a site exists. More generally (1) prices many sites in a common output. The argument leaves open the case where every boundary point has a bare root neighbour, including the [confinement case](TightBoundary.md#4-confinement-of-the-marks). It also leaves open whether the required supported pairs and private selections can coexist at first-failure order.

Here is a control for the local minimality claim. Take two disjoint odd cycles of lengths at least five, designate one closing edge per cycle as a target, and join one endpoint of each closing edge by a bridge. Call all nontarget edges demands. Put the whole link in one row. Give each demand its own old triangle tip, and give every link point and every such tip a separate bare leaf. Give each target a separate root adjacent to its ends. Add a site seeing just the link. Also add the [triangle-free selector](QuadraticWitnesses.md#3-a-selector-with-a-single-unit-of-slack) with one distinguished point per demand, adjacent additionally to the two leaves of its ends. The distinguished points are independent. These new contacts are bare and the graph is four-clique-free.

Let $k$ be the number of leaf pairs plus the selector independence number. In the old graph every top of size $k$ must take a distinguished point, hence both ends of some demand. Conversely the projection consisting of exactly the ends of any one demand is attained by taking the corresponding selector maximum, the two ends and all other leaves. The roots return universally. The full row excludes all site-using excesses, and even relaxing both targets cannot beat the leaf and selector bound without the site.

For sufficient rows each demand must therefore have both ends retained or an isolated retained end, by its displayed top. Omitting any point forces its demand neighbours isolated, which forces their demand neighbours omitted. The demands form a connected tree. Each even path around a cycle forces the two closing endpoints into the same state, necessarily omitted since they are adjacent. The bridge forbids both omissions. Thus the full row is minimal, even though the demand graph alone is a tree. This example tests the contact mechanism only. Its leaf bound prevents any old excess, so it cannot have the required surplus order.

[Checks](live_boundary.py) test the two constructions and the private witnesses. These are paper arguments.
