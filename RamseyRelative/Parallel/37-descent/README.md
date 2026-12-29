# Round 4 · 37 · Descent in the marked count

**The general exclusion of a unique triangle edge remains open.** The following structural restrictions apply to any first failure chosen as in §1.

* Every marked vertex survives iterative deletion of edges in just one triangle. The triangles lost in this entire procedure each have a **private** $(C+1)$-witness in the original host. The incidence bound in [§2](#2-deleting-a-marked-edge) controls simultaneous defects on any specified edge.
* If $xy$ is in just $xyz$, the third vertex $z$ has at least **six** neighbours on edges in at least two triangles. At equality the link on these neighbours is forced, every triangle at $z$ is private, and after the first layer of deletions a second deletion is forced. If either endpoint has just five such neighbours, the lower bound at $z$ is **seven**.
* There are joint order bounds for a whole star of unique edges in terms of actual Ramsey differences. They use the surviving triangle witnesses in the remainder.
* The local conditions alone have a sharp limitation. For any fixed budget of old bare adjacencies one may erase, [Obstruction](Obstruction.md) gives saturated noncolourable hosts with exactly one unique edge resisting **every** reduction of the marked count within that budget. A variant forces arbitrarily many simultaneous defects. These hosts have explicit full comparisons.

**Follow-up on six thick neighbours.** [Six.md](Six.md) constructs a cap-$(C-1)$ host on $n-3$ labels when the row graph on $A'$ is connected and no four-cycle on $52$ has its two intermediate points in $P$. Smaller-cap induction and an edge merge then give the full comparison. The note also treats simultaneous private-witness demands, gives a second exclusion at the tight order bound and constructs a saturated six-neighbour example below first-failure order.

All results here are paper proofs. The companion notes contain the incidence argument, the obstruction and the six-neighbour analysis.

## 1. Optimization and markings

For a finite simple graph a safe set avoids triangles and bare pairs (edges in no triangle). The remaining edges are marked. Use $M_4(C)$ for the maximum K₄-free order at safe cap $C$ and $M_3(C)$ for the maximum triangle-free order at independence cap $C$, with both zero at zero. Assume the least failing cap $C$, so $M_4(C)>M_3(C)$ and equality holds below $C$. Use order $n=M_3(C)+1$. Intrinsically safe sets of induced graphs stay safe in the host, since any edge witnessing triangle membership there keeps its witness. This justifies restriction to $n$. The reverse fails already on two vertices of a triangle.

Among **all** K₄-free graphs at this order and safe cap at most $C$, minimize the marked count and then maximize the bare count. Call a minimizer $G$. Its cap is exactly $C$ by smaller-cap induction. A signing splitting every triangle would give a triangle-free graph of order $n$ on either sign with all bare edges retained. Every independent set on that side would be safe. Thus $G$ is noncolourable and has marked edges. The comparison can otherwise use arbitrary labels and edges.

Unless discussing the terminal walk in §7, **recompute** the markings of each new host. Adding an edge on a nonadjacent pair with no common neighbour creates just a bare edge and preserves all triangles. Thus $G$ has diameter at most two. Each neighbourhood is safe by K₄-freeness and its internal edges having the centre as witness, so $d_v\le C$.

The multiplicity of an edge is its number of common neighbours. Call multiplicity one **thin** and multiplicity at least two **thick**. Write $B_v$ for the bare neighbourhood, $b_v=|B_v|$, and $t_v,h_v$ for the numbers of thin and thick spokes. Put $d_v=b_v+t_v+h_v$. Let $L_v$ be the full induced graph on marked neighbours. It is triangle-free. Every edge of this link is marked in $G$.

## 2. Deleting a marked edge

For $e=xy$ write $Z=N(x)\cap N(y)$ and $m(e)=|Z|$. Erasing $e$ loses exactly the triangles $xyz$ with $z\in Z$. The newly bare pairs are precisely the thin spokes $xz,yz$ in this list. A set newly safe after the edit has the following exact description.

1. It contains $x,y$, has no old bare pair and no old triangle except ones through $xy$.
2. It meets $Z$ nontrivially, and **each** included $z\in Z$ has both $xz,yz$ thick.

Necessity follows by listing the changes. Conversely none of the forbidden pairs or triples of the new host remains inside such a set. The set $Z$ is independent by K₄-freeness. Erasure strictly lowers the marked count, so a witness $W$ of size $C+1$ exists. Dropping either endpoint from any newly safe set makes it safe in $G$, so $C+1$ is also the new maximum. In particular every marked edge has a triangle with the other two edges thick. Every thick edge belongs to an all-thick triangle. No triangle has two thin edges.

For any set $U$ of marked edges let $R(U)$ consist of all triangles touching $U$. [Incidence §§1–3](Incidence.md) proves
$$
 |R(U)|\ge |U|,\qquad
 \min_W |\{T\subset W:T\text{ an old triangle}\}|
 \ \le\ 1+\min_{U\ni e}(|R(U)|-|U|),                    \tag{1}
$$
where $W$ ranges over the witnesses for deleting just $e$. If $|R(U)|=|U|$, **each** triangle in $R(U)$ has a witness with that sole old triangle and no old bare pair, called private below. The proof balances real weights on the incidence matrix, erases all positive coordinates together and makes the negative coordinates bare. It verifies the transfer back to the specified single erasure.

In particular sequentially peeling thin edges, with fresh multiplicities, gives a private witness for every removed triangle. Every marked vertex remains in the final graph, whose nonempty links have only nonbipartite components. In the original triangle graph joined across double edges, a unique edge heads a tree of $j$ triangles with exactly $j+1$ incidences of multiplicity at least three. No second unique edge occurs anywhere in that tree. See [Incidence §4](Incidence.md#4-peeling-and-the-two-lowest-multiplicities).

## 3. A private witness and new bare edges

Let $xy$ be thin with triangle $xyz$. A witness $W=T\cup\{x,y,z\}$ has $|T|=C-2$. Put $P=T\cup\{z\}$. It is intrinsically safe in $G-\{x,y\}$, since an edge of $P$ losing all witnesses there would give another old triangle in $W$. Its only one-point extensions in ambient safety are **exactly $x,y$**. Indeed any other extension $u$ misses at least one of $x,y$, say $x$. Then $P\cup\{u,x\}$ is safe of size $C+1$. More generally for a witness at arbitrary $xy$, every outside extension of $W-\{x,y\}$ must see both endpoints and must conflict separately with each by a triangle through a point of $W-\{x,y\}$, since the two contacts are marked. The two points must be different by K₄-freeness.

In fact, write any such $W$ as $\{x,y\}\cup F\cup T_0$ with $F=W\cap Z$. Among $Z-F$ at most one point can extend $T_0$. Indeed $Z$ is independent, so such points extend $T_0\cup F$ even **jointly**, and $|T_0\cup F|=C-1$. Any such point must have both spokes thick by the preceding two conflicts (the witnesses are in $T_0$). Thus **every** tip of a triangle on $xy$ having a thin side other than $xy$ is already blocked by $T_0$ alone. In particular if $F$ includes all tips having both spokes thick, $W-\{x,y\}$ has only the two extensions $x,y$.

Returning to the thin case, even $T$ has at most two one-point extensions outside $W$. Such a point $u$ must see two triangle vertices, since otherwise the other two could be added with $u$. It sees exactly two, and the pair is $xz$ or $yz$. In the first case $u$ misses $y$. Extending by $u,y$ and either of $x,z$ forces two distinct contacts in $T$ as above. Two points of this first type would be independent as common neighbours of $xz$, and could be added together with $y$ to $T$, impossible. Exchange $x,y$ for the second type.

There is a simultaneous test that can kill private witnesses even though it leaves the triple $xyz$ unpaid. Define
$$
 E_x=\{u\in N(y)-\{x,z\}:N(u)\cap N(x)=\{y\}\},
$$
and define $E_y$ symmetrically. For **every** independent $A\subseteq E_x$ and independent $B\subseteq E_y$, some private $T$ avoids $A\cup B$. Indeed erase $xy$ and insert $xA,yB$. The sets are disjoint by uniqueness, the inserted pairs were absent and are now bare, and no triangle can use both new stars. The two remaining sides of $xyz$ stay marked. This is a descent unless such a witness survives. In particular either some $T$ misses both eligible sets or two witnesses have disjoint traces there. Use as $A,B$ the traces of any first $T$, independent since two adjacent points in either trace would form another triangle with its old centre.

A separate unrestricted test holds at any marked vertex $v$. No independent set in $G-v$ can hit every **intrinsically** safe $C$-set there. Otherwise replace all contacts of $v$ by exactly that row. All new spokes are bare, and the remaining graph has its intrinsic markings, giving a descent. The proof allows loss of old bare contacts at $v$.

## 4. Independent covers and minimal obstructions

Write $D_v$ for the graph on $V(L_v)$ with just the **thick opposite edges**. These are precisely the link edges still in a triangle after deleting $v$. Fix one connected component $J$ of $L_v$. Keep its spokes to $A\subseteq V(J)$ independent in $J$, deleting the rest. Retain all other host edges.

* A retained spoke in that component becomes bare, by independence and separation from other components. It pays every destroyed triangle meeting that spoke.
* When both spokes are erased, the opposite edge becomes bare exactly if thin. Any other triangle witnessing it avoids $v$ and survives.

Hence covering all $D_v$-edges in $J$ with $A$ is necessary and sufficient to pay every lost triple **within itself** for this operation. It suffices for descent, since each component has an edge and some spoke must be erased. Absence of a cover by itself does not prove a cap violation.

There is an exact obstruction test for this cover problem on any such link. Give each point a bit for membership. For every link edge forbid $11$, and for every required edge also forbid $00$. Each forbidden pair $(i=s,j=t)$ gives arcs $(i,s)\to(j,1-t)$ and $(j,t)\to(i,1-s)$. Failure is equivalent to two paths between opposite literals, one in each direction. Necessity of consistency follows by propagation. Conversely in the absence of such a pair, order the strongly connected components topologically and take the later component of each complementary pair. The reversed complementary arc shows a true literal cannot imply a false one. Thus minimal inconsistent clause sets are exactly inclusion-minimal unions of such path certificates, using simple paths in the literal graph. In particular a required odd cycle is an obstruction, and after the required graph is bipartite the remaining test chooses one shore per component subject to the forbidden $11$ pairs.

In the minimizer **each component even of $D_v$ is nonbipartite**. Otherwise sign just its spokes by the two shores (one sign suffices for an isolate). A touched triangle with thick opposite edge already has both signs. For a thin opposite edge give it a missing sign if needed. This is consistent because each such edge is used only once. It gives a forbidden nonzero partial signing, as in [Incidence §1](Incidence.md#1-local-descent-and-rank). Equivalently one can erase the positive edges and keep the negative ones as bare pairs.

Let $H$ be the graph of thick edges only, and $H_v=H[N_H(v)]$. The thin spokes are leaves in $L_v$ and also in $D_v$ since their unique opposite edge is thick. Removing them from $D_v$ gives $H_v$. Every component of $H_v$ thus contains an odd cycle. In particular $h_v\ge5$ whenever $v$ is marked.

Put $\epsilon_v=|E(H_v)|-h_v\ge0$. For every thick $vw$ let $a_{vw}$ count the all-thick triangles on it. Then
$$
                 a_{vw}\le 1+\epsilon_v+\epsilon_w.          \tag{2}
$$
Indeed apply (1) to the union of the marked stars at $v,w$ and include all thin opposite edges in their links. Every triangle touching these columns meets $\{v,w\}$. Each such triangle containing a thin edge cancels against its own distinct thin column. There remain $|E(H_v)|+|E(H_w)|-a_{vw}$ rows and $h_v+h_w-1$ columns. At equality every triangle at either site is private. Using just one star gives the same privacy at $v$ whenever $\epsilon_v=0$. More generally (1) gives $k(e)\le1+\epsilon_v$ for any marked edge $e$ at $v$, with $k(e)$ the minimum on the left of (1).

## 5. Joint changes and the six-neighbour case

Here is a two-site test independent of (2). For a marked pair $vw$ let $U=N(v)\cap N(w)$. Choose independent sets $A_v\subseteq V(L_v)-\{w\}$ and $A_w\subseteq V(L_w)-\{v\}$, each covering its link edges that still lie in triangles in $G-\{v,w\}$. Replace the exterior rows by $B_v\cup A_v,B_w\cup A_w$. These are independent. Their intersection is $A_v\cap A_w$, since every common neighbour was on a triangle with $vw$. Either of the following would give a descent.

* If the rows are disjoint, retain $vw$ as a bare edge.
* If $U\subseteq A_v\cup A_w$, erase $vw$.

All retained spokes are now bare. The specified choice pays the triangles through both sites. A triangle through just one site is paid by a spoke or by its opposite edge as in §4.

Consequently if $vw$ is thick and $a_{vw}\le3$, at least one of $L_v-w,L_w-v$ is nonbipartite. Otherwise choose a shore on each side. Among the common neighbours with both contacts thick at most three of the four membership patterns occur. Choose the two flips independently so the missing pattern becomes $11$. A common neighbour with a thin contact is isolated on that side after deleting the other centre, so leave it out on that side. The disjoint-row test applies. A slightly stronger version needs only one bipartite link and an independent cover on the other. Fix the other cover and try both shores of the bipartition. For both choices to have both $00$ and $11$ present requires all four original patterns on the common neighbours with both contacts thick. At the other common neighbours freely set the isolated bit opposite the other bit.

**Joint test at the entire triangle.** Suppose $xy$ is thin with sole triangle $xyz$. Put $J=G-\{x,y,z\}$. At each site $i\in\{x,y,z\}$ allow any independent $A_i$ among its exterior marked neighbours covering the link edges still triangular in $J$. For each admissible $A_z$, at least one $i\in\{x,y\}$ must have the following property. For **every** admissible $A_i$, among the exterior common neighbours of $i,z$ both patterns $00$ and $11$ occur for membership in $A_i,A_z$. This includes the case of an empty domain at $i$.

Indeed if both endpoints admit a choice avoiding one pattern, make those choices together. Use $B_i\cup A_i$ as the exterior rows at all three sites. For each of $xz,yz$ retain the pair if $11$ is absent and otherwise erase it, in which case $00$ is absent. These decisions pay every triangle through two sites and an exterior point as in the two-site test. The pair $xy$ has no exterior common neighbour. Retain it just when both other pairs are erased. The site graph is triangle-free with at least one edge, so the original triple is paid and every remaining site contact is bare. A triangle through one site is paid by an exterior spoke or by an opposite edge bare in $J$. This contradicts minimality. In particular, the two endpoint choices can be tested separately **for the same choice at $z$**.

**Structure at the third vertex.** In $H_z$ the vertices $x,y$ are nonadjacent and have no common neighbour, even outside the link except for $z$ itself. Since $H_z$ is triangle-free with an odd cycle, $h_z=5$ would give a pentagon, impossible. If $h_z=6$ then $H_z$ contains a chordless pentagon and the sixth point has one or two neighbours on it (it cannot be isolated). Two would make it a twin of a pentagon vertex, with every pair at distance at most two. Thus there is just one, and up to labelling
$$
 H_z:\quad 0\,1\,2\,3\,4\,0\ \text{and } 05,\qquad
 \{x,y\}=\{5,2\}.
$$
Indeed only $5$ and one of $2,3$ can be at distance greater than two. The thin opposite $52$ excludes $53$ by triangle-freeness of the full link. This determines $L_z$ on the thick neighbours. All other vertices of $L_z$ are leaves. In particular **only one** thin edge can be rooted at such a $z$. We have $\epsilon_z=0$, so every triangle at $z$ has a private witness. On simultaneously removing every original thin edge, $z5$ is left in exactly one triangle, $z50$. Every thick edge retains at least one triangle by §2, so this is a genuine new singleton.

There is a compatibility test already in the **original** host. Take witnesses $W=T\cup\{5,2,z\}$ for deleting $52$ and $W'=T'\cup\{z,5,0\}$ for deleting $z5$. The latter form is compulsory since $z50$ is the only all-thick triangle at $z5$. By §3, $T\cup\{z\}$ and $T'\cup\{0\}$ are safe $(C-1)$-sets with exactly the extensions $\{5,2\}$ and $\{z,5\}$ respectively. Moreover $2$ is blocked by $T'$ alone, as $52$ is thin. Thus $2$ has a bare contact in $T'$ or makes a triangle with two of its points, whereas $T\cup\{2\}$ is safe. In particular $T\ne T'$ for **every** choice of the two witnesses.

For an endpoint with $h_x=5$, $H_x$ is a pentagon and $a_{xz}=2$. Equation (2) gives $\epsilon_z\ge1$, ruling out the six-neighbour shape. In fact all five cycle neighbours of a six-neighbour centre have positive excess by (2). None has thick degree five, nor does the leaf, since $a_{z5}=1$. A further constraint comes from the two-site test. If $h_x=5$, $L_x-z$ is bipartite (a path with leaves and possible isolates), so $L_z-x$ contains an odd cycle. Its vertices must be thick neighbours of $z$. Let $p_x(z)$ count thin edges at $x$ rooted at $z$. The $2+p_x(z)$ neighbours of $x$ among the thick neighbours of $z$ form an independent set. An odd cycle in $L_z-x$ needs at least three vertices outside that independent set. Thus
$$
                       h_z\ge 6+p_x(z).                     \tag{3}
$$
The same proof gives $h_w\ge 1+a_{vw}+p_v(w)+3$ whenever $vw$ is thick, $a_{vw}\le3$ and $L_v-w$ is bipartite.

## 6. Ramsey differences with shared costs

Write $M(c)=M_3(c)$, $\Delta=M(C)-M(C-1)$ and $\tau$ for a minimum vertex-cover size, also for a hypergraph. The following strengthens [Contact (2)](../../Contact.md). For a nonempty ambient safe set $S$ of size $s$, let $B(S)$ be the outside vertices individually incompatible with $S$. On $P=V(G)-(S\cup B(S))$ form a hypergraph $\mathcal H(S)$ of all triangles in $G[P]$ containing a pair with a common neighbour in $S$. Then
$$
 M(C)-M(C-s)\ \le\ s-1+|B(S)|+\tau(\mathcal H(S)).         \tag{4}
$$
Delete $S,B(S)$ and a cover of the hypergraph. Any intrinsically safe set on the induced remainder extends by $S$. Single-point incompatibilities are absent. Any remaining pair that would complete a triangle with one point of $S$ is now bare if present, since **all** its triangle witnesses on the remainder have been removed. Thus the induced cap is at most $C-s$. Use induction only on its order and cap, then substitute $n=M(C)+1$.

For $S=\{v\}$ write $\mathcal H_v=\mathcal H(S)$, and set $\omega_v=b_v+\tau(D_v)$. In particular
$$
 \Delta\le b_v+\tau(\mathcal H_v)\le\omega_v
       = d_v-\alpha(D_v),\qquad
 b_v+\alpha(L_v)\le C.                                   \tag{5}
$$
A cover of $D_v$ meets every hyperedge. Bare neighbours and an independent set in $L_v$ are independent together. For a thick $vw$ its common neighbours form an independent set in $L_v$, so
$$
 a_{vw}+p_v(w)+p_w(v)=m(vw)
       \le\min\{C-b_v,\ d_v-\Delta,\ C-b_w,\ d_w-\Delta\}.  \tag{6}
$$
The partition on the left uses the absence of two thin edges in a triangle. In particular (3) and (6) bound how many thin edges can share one endpoint and root. Also $\Delta\le b_v+h_v$ since the thick neighbours cover $D_v$. For the six-neighbour case, the pentagon with a leaf has independence three and a cover of size three. Adding the $t_z$ thin spokes as link vertices costs at most $t_z$ more cover points. Thus
$$
 b_z\ge\Delta-\min(6,3+t_z),\qquad
 \Delta+3\le d_z\le C.
$$

There is a second order restriction using completion. Count walks of length two from $v$. Exactly $2|E(L_v)|$ end in the neighbourhood, and $d_v$ return to $v$. Every non-neighbour other than $v$ is reached. A vertex outside $N[v]$ witnessing a link edge contributes at least one repeated endpoint. Such outside witnesses together cover $\mathcal H_v$ since the third point of a triangle on a link edge must be outside $N[v]$ by K₄-freeness. Therefore
$$
 M(C)\le C d_v-2|E(L_v)|-\tau(\mathcal H_v)
 \le C d_v-2|E(L_v)|-\max(0,\Delta-b_v).                  \tag{7}
$$

In the six-neighbour case $|E(L_z)|=7+t_z$, counting the pentagon, $05,52$ and the leaves. Thus (7) requires $C d_z\ge M(C)+14+2t_z+\max(0,\Delta-b_z)$.

**Joint version.** Suppose $G[S]$ is connected and all its edges are thin, allowing a singleton. This makes $S$ safe. Let $Z$ consist of the roots (third vertices) of those edges and $Z_v$ the roots used at $v\in S$. Write $B=\bigcup_{v\in S} B_v$. Then $B(S)=B\cup Z$ and
$$
 M(C)-M(C-s) + \rho + \sum_{v\in S} b_v-|B|+|B\cap Z|
 \ \le\ \sum_{v\in S}\omega_v,\qquad
 \rho=\sum_{v\in S}|Z_v|-s-|Z|+1\ge0.                    \tag{8}
$$
Indeed the incidence graph on $S\sqcup Z$ joining $v$ to $Z_v$ is connected, giving $\rho\ge0$. In $D_v$ each root in $Z_v$ has a distinct pendant neighbour in $S$, by thinness of the corresponding spoke and thickness of its opposite edge. A minimum cover can be chosen to contain all those roots by exchanging omitted roots for their leaves. Hence $\tau(D_v-Z_v)=\tau(D_v)-|Z_v|$. The union of covers after removing these roots, restricted to $P$, covers $\mathcal H(S)$. Substitute into (4).

For a single thin $xy$, (8) gives $\omega_x+\omega_y\ge M(C)-M(C-2)$. For $S$ consisting of $x$ and all its thin neighbours it gives the entire difference $M(C)-M(C-1-t_x)$ with the indicated overlap savings. Those neighbours are independent since adjacent ones would put two thin spokes in one triangle. No consecutive gap value is assumed.

## 7. Tests on the actual forcing constructions

These are symbolic tests for all allowed parameters of [31 §§2–5][31] and [36, Walk §§1–2](../36-synthesis/Walk.md). They do not postulate particular interiors of the signal senders.

**At a root.** The link consists of two pentagons sharing just $0$. The nine spokes have multiplicities four at $0$ and two elsewhere. Every link edge has another witness off the root. Otherwise it could be recoloured freely off the root, and a spoke assignment satisfying the other nine clauses could be completed by choosing the edge colour, contradicting noncolourability. This uses the actual removable clauses of 31. Thus $D_a=H_a=L_a$, with ten edges, $\epsilon_a=1$, $\alpha=4$ (two disjoint four-vertex paths after dropping $0$, or at most three points if $0$ is taken), and $\tau=5$. There are two distinct minimal required odd cycles. The root passes the obstruction in §4 and would need $\Delta\le b_a+5$ by (5) at first failure. No thin edge is rooted there or incident with it. This makes no multiplicity assertion about arbitrary sender interiors.

**Private witnesses.** For each core triangle $Q$ in 31, take the full-pattern shores, every group extra and the selector $L(Q)$ together with $Q$. The selector has $q+\ell-3$ points and no edges to $Q$ or within itself. This gives $C+1$ points with just the three edges of $Q$. In 36 use this choice in one core of layer $i$, the full independent defaults on the other cores and all of $U_i$. The result has $k+1+m=C+1$ points with the same sole triangle. Consequently the cap test after **any** nonempty marked deletion on either family is exact under the following restriction. Delete only marked edges, without additions. Every broken triangle must contain a newly bare pair, since otherwise its displayed witness becomes safe. The converse follows from preserving every old constraint. This explains what the triple test detects even without inspecting the senders.

**An actual descent on 31.** At root $a$ erase every marked spoke, keeping $B_a$. Take extras $f\in E_t,g\in E_u$ in distinct groups and insert $fg$. Their switch neighbours are disjoint and no pattern point sees extras of two groups. Thus $fg$ is bare. Off $a$ any new safe set stays safe in the old host. A set of size $C+1$ using $a$ needs $C$ other points avoiding $B_a$. The switch size forces every switch to be used, one shore at each. In a proper pattern $P$ all points of $Z_P$ assigned to $a$ are unavailable, as is $a$ in the old part. The other core points paired with their assigned points contribute at most $q-1<z_P$, so the pattern falls short. In the full pattern all extras are needed by the selector bound, contradicting $fg$. This is a strict reduction of marked count on the host. The original bare completion test also fails on $f,g$.

**An actual descent on 36.** Use the two switch erasures of [Walk §4](../36-synthesis/Walk.md#4-two-common-erasures) directly on the host. Remove **all** incidences of the $d$ roots, keep them independent and give them the following new contacts in each layer. Choose one distinct switch per core. On the first switch erase an edge and join every root to its two ends. At switch $j\ge2$ choose one point $w_j$, give root $j$ the entire opposite shore and every other root just $w_j$. These rows are independent after erasure. No triangle uses a root and no new triangle occurs elsewhere. Some old bare contacts at roots were sacrificed.

For a safe set using $r$ roots, the part in each layer together with the remaining core contributes at most $k-r$ **excluding the roots**. An empty switch or a switch using both ends of the erased edge already gives this by the shore-size margin, since a mixed switch contributes at most two. Otherwise the old pattern bounds apply to ambient safety on the remaining core and private points, since all their old bare edges except the two specified erasures persist. If $r>0$ the first switch loses one point. If $r\ge2$ every selected $j\ge2$ loses another point at its switch, since the opposite shore and $w_j$ are forbidden. This gives the stated loss. With just $U_i$ used among the classes, its points, targets and points of $Y_{1-i}$ total at most $m$ by the two labels per private point in Walk §2 (at most one of its two associated targets can occur). The rest contributes at most $k-r+r$. With both classes or neither, the total is at most $2+|Z|-b+2(k-r)+r\le C$ in Walk notation. Thus this is a descent with all other marked edges left in place as adjacencies. Neither descent uses a terminal signing.

**Restriction warning.** An existing walk freezes the original bare and marked labels on the restriction. Each side still has independent sets safe in the original host. Triangle counts can only fall, a surviving triangle remains an old one, and a new intrinsic bare pair may still carry a frozen sign. Neither optimality, completion, lower multiplicity bounds, private witnesses nor link obstructions automatically transfer. In fact a good terminal signing splits every surviving triangle, so its restriction to intrinsically marked edges would itself be a nonzero partial signing whenever a triangle remains. If a private witness is wholly retained, its only old triangle persists, but other pairs could turn bare upon intrinsic recomputation. The displayed selector witnesses with just the three edges do not have that latter problem when retained. The order argument in (4) requires intrinsic safety of the induced remainder, and uses no correspondence of independent sets after applying induction.

## 8. Handoff and provenance

For the **six-thick-neighbour** case the remaining implications are in [Six §6](Six.md#6-scope-and-handoff). The incidence equality supplies a private witness for every triangle at $z$. A putative repair must account for witnesses at both stages of the peeling. For general $h_z$, pass the excesses (2), the root multiplicities (3), (6) and the joint costs (4), (8) to synthesis. [Obstruction](Obstruction.md) shows that bounding bare losses independently of the order cannot follow from saturation, local rigidity and private witnesses alone. Exploiting the actual order is still necessary for that approach.

* Refreshed branch `research/rr-36-synthesis` at `382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b`, identical to the reference. New isolated checkout and branch `research/rr-37-descent`. Only `RamseyRelative/Parallel/37-descent/` is added.
* [31][31] was read separately at `dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500`. Its README blob is `a64d9b4dcda2ce27925a65b2efe1eaf7a7665de6` as in [Sources.json](../36-synthesis/Sources.json). Other inputs are [the induction](../../README.md#target-and-induction), [Contact](../../Contact.md), [Paired §3](../../Folding/Paired.md), [Blocker §4](../../Traces/Blocker.md), [36](../36-synthesis/README.md) and [Walk](../36-synthesis/Walk.md). Blocker's edge criticality is for an independent set on one side. The witnesses in §2 instead use the intrinsic graph after deletion.
* **Finite evidence and kernel checks.** No finite search, solver, numerical endpoint calculation or Lean claim is used. The forcing tests above are proofs for the stated families. No search limits or negative computation certificates arise. The following are Git provenance checks for the initial report, from a checkout with the indicated commit objects. The follow-up checks are in [Six §6](Six.md#6-scope-and-handoff).

```bash
base=382a8ce89e9e4bf649b2d4606ebbce60a40b5b1b
pin=dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500
git rev-parse "$pin:RamseyRelative/Parallel/31-exchange/README.md"
report=43a8d15d6ae446ed1e90314cde3b60411534abe5
git rev-parse "$report^"
git diff --check "$base" "$report"
git diff --name-status "$base" "$report"
```

Expected at the report commit are the README blob above, the base SHA, no whitespace diagnostics and just three additions in this directory, `Incidence.md`, `Obstruction.md` and `README.md`.

[31]: https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md
