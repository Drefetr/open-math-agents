# Simultaneous requests after exact order recovery

**Result.** In a graph of maximum order $L(C)$ at safe cap $C$, delete $k\ge1$ vertices. If one compatible family of labels can repay all $k$ deletions by the cover construction below, the remainder has an **intrinsic maximum through the entire family**. It can avoid any independent set with at most $k$ contacts into the joint neighbourhood, counted on the neighbourhood side. Several independent veto sets can be imposed on the same maximum under an intersection bound. This works for nearby points even when no long-distance veto is available.

In particular, suppose $x,y$ have distance three and one internal vertex $a$ meets every three-edge path between them. In $H=G-a$, write $J=N_H(x)\cup N_H(y)$. For every independent $A$ outside $\{x,y\}$ with $|N_H(A)\cap J|\le1$, there is an intrinsic $C$-set containing both $x,y$ and avoiding $A$. Thus any other point compulsory for this pair has at least two neighbours in $J$. Section 4 gives a version with additional positive requests.

## 1. Order and a common row

Write $s(H)$ for the largest set size avoiding triangles and bare edges, and $L(C)$ for the largest order of a four-clique-free graph of rank at most $C$. Use [maximum order first](DistanceRecovery.md). No minimization of marks is needed here. At a least failing cap $L(C)>M(C)$, where $M(C)=R(3,C+1)-1$. At every smaller cap use $L(c)=M(c)$.

In fact take any four-clique-free $H$ of order $L(C)-k$ and rank at most $C$. All bare edges, neighbourhoods and triangles below are **intrinsic to $H$**. For a deletion from a maximum-order graph this rank bound holds because any surviving originally bare edge stays bare. A newly bare pair in $H$ is forbidden throughout.

Choose independent labels $I$ with $J=N_H(I)$. Suppose $J$ is safe in $H$ and every point bare-adjacent to some label is isolated in $H[J]$. Choose a triangle-free graph $F$ on $I$, requiring disjoint neighbourhoods in $H$ on each edge of $F$. Install its edges. These edges are bare and create no triangle. A new site on the full row $J$ is a vertex adjacent precisely to $J$. Sites are mutually nonadjacent. No old bare edge becomes marked, and no four-clique occurs.

Write $\tau(F)$ for the vertex cover number. A selection using any full site can take back all missing labels in $H$ once the sites and installed edges are discarded. Indeed every bare neighbour is excluded and each link edge at a label gives a triangle with the site. The missing labels cover $F$. Hence $\tau(F)$ full sites preserve cap $C$ as in [CoverRequests](CoverRequests.md). Maximum order gives
$$
                            \tau(F)\le k.
$$
Assume equality for the rest of this note. For the distance-three assertion take $I=\{x,y\}$ and $F=xy$. In $H$ the two neighbourhoods are disjoint and anticomplete, so the conditions hold. The same conclusion applies when $x,y$ had distance two and deleting $a$ eliminates **all** their paths of lengths two and three.

## 2. One independent veto at a cost of $k$ contacts

Take independent $A\subseteq V(H)-I$, allowing points of $J$. Put $D=N_H(A)\cap J$. Write $\delta$ for $C$ minus the largest safe size through $I$ avoiding $A$. Then
$$
                    \boxed{\quad \delta\le (|D|-k)_+.\quad}          \tag{1}
$$

Install $k$ full sites and one special site with row $(J-D)\cup A$. The latter is safe with all points of $A$ isolated. These assertions hold even if $A$ meets $J$. There is no label in any row. A safe $(C+1)$-set exists by order. It uses the special site since the full sites alone preserve cap. Its old part $T$ is safe in $H$, misses $A$, and omits a cover $Z=I-T$ of $F$.

If any full site occurs, restoring all $Z$ gives at least $C$ points through $I$ missing $A$. In fact all $k+1$ sites occur and $|Z|=k$. Otherwise $|T|=C$ and every blocker of a missing label meets $D\cap T$. Deleting these points and restoring $Z$ proves (1).

**Actual obstruction.** If $\delta>0$, only the special site occurs. In that same $T$, project each blocking singleton or link edge of each missing label to any point it has in $D\cap T$. For every subset of $Z$ its projected union has size at least the subset size, by returning that subset. The full union has size at least $|Z|+\delta\ge k+\delta$. Thus a failed veto costs actual selected contacts. For $A=\varnothing$ this proves the existence of the claimed common maximum. Taking $A$ to be a singleton gives the compulsory-point bound.

## 3. Different vetoes on different sites

Use $k+1$ independent sets $A_j$ outside $I$, possibly overlapping, and put $D_j=J\cap N_H(A_j)$. Give site $j$ row $(J-D_j)\cup A_j$. For nonempty index set $P$, take the family $\mathcal B_P$ of original bare neighbour singletons and link edges at labels of $I$ which meet **every** $D_j$ for $j\in P$. Let $b(P)$ be its minimum transversal size. Suppose
$$
 \begin{aligned}
 b(P)&\le k-|P| &&(1\le |P|\le k),\\
 b(P)&=0        &&(|P|=k+1).
 \end{aligned}                                                       \tag{2}
$$
Then one intrinsic maximum through $I$ avoids **all** the $A_j$.

Indeed choose a safe $(C+1)$-set by order and let $P$ index its selected sites. Its old part $T$ misses at least $k$ labels. Each active blocker at a missing label meets every $D_j$ for $j\in P$, since otherwise it is excluded by a site. Discarding a minimum transversal from $T$ and restoring all missing labels gives at least $C+1-|P|-b(P)+k$ points. For a proper $P$ this is impossible. Thus all sites occur, $T$ misses the whole veto union, and no blocker remains. Restoring the labels proves the claim.

For unmarked labels $b(P)=|\bigcap_{j\in P}D_j|$. For marked labels an edge can meet different sets at different endpoints. After paying for the compulsory singletons, one must still cover the surviving edges. For example a link edge $ab$ can survive two rows omitting $a$ and $b$ respectively if each remaining endpoint is still nonisolated. The intersection alone would miss it.

One sufficient test for arbitrary links is that each $D_j$ has size at most $k-1$ and no blocker touches two distinct $D_j$. Then every family for two or more sites is empty. With all $D_j$ empty this gives simultaneous avoidance of any $(k+1)$-colourable set anticomplete to $J$ outside $I$.

## 4. Additional positive requests

Take $P$ outside $I$ with $I\cup P$ independent, and independent $A$ disjoint from both. Use the same $k$ full sites on $J$ and a special site on any safe row $R$ disjoint from $I\cup P$ containing $A$ as isolates. Call a bare neighbour singleton covered when its point is isolated in $R$, and a link edge covered when both endpoints are in $R$. Require

* one common set of at most $k$ points outside $I\cup P$ meeting every uncovered blocker at labels in $I$,
* for each $p\in P$, at most one point outside $I\cup P$ meeting every uncovered blocker at $p$.

Then one intrinsic maximum contains all $I\cup P$ and avoids $A$. In the order witness the special site must occur. With any full site present, all missing $I$ return for free. With only the special site present, at least $k$ missing labels of $I$ pay for the common deletion. Each missing point of $P$ pays for its own deletion in either case. Delete only selected points of the indicated sets. Independence permits all insertions simultaneously, and no inserted point belongs to $A$.

In particular after the one-vertex deletion of section 1, one exceptional contact may be shared by the endpoint pair in addition to one per extra request. This allows overlaps between all the neighbourhoods. There is no assumption of independent existence of the separate maxima.

## 5. Charging the deleted vertices in the minimal graph

Now also minimize marks at order $L(C)$, then minimize bare edges, and let $H=G-X$ with $|X|=k$. Write $m,b$ for counts of marked and bare edges and $c(J)$ for the number of nonisolates of $H[J]$. Installing $F$ and the $k$ full sites gives a graph of order $L(C)$ and rank at most $C$. It adds exactly $kc(J)$ marks to $H$, with no change to the status of surviving edges. Thus
$$
 m(G)-m(H)\le kc(J).
$$
At equality also $b(G)-b(H)\le |E(F)|+k(|J|-c(J))$ by the final tie-break.

In particular, if $x,y$ are unmarked and deleting a third point $a$ puts them at distance at least four, then **$a$ must be unmarked**. The full row is independent, and
$$
                \deg_G(a)\le1+\deg_H(x)+\deg_H(y).
$$
Consequently any two nonadjacent unmarked vertices either have an unmarked internal point common to every path of length two or three, or no single internal point meets all such paths. In the latter case there are two internally disjoint such paths. Indeed separate off the length-two paths. If none exist the length-three paths correspond to a bipartite graph between disjoint neighbourhoods, where matching and cover numbers agree. This provides a structural alternative even when no tight one-point deletion exists.

## 6. Sharp local control

Take $H$ to be a pentagon $0,1,2,3,4$ and the edge $56$. Use $I=\{0,5\}$, $F=05$, $J=\{1,4,6\}$. Gluing adds $05$ and a point adjacent to $J$ and gives a triangle-free graph of order eight and independence number three. Here the order argument can be run entirely in the triangle-free class, with $M(3)=8$. Indeed all rows below are independent, and a triangle-free graph on nine vertices with independence number at most three would have all degrees three. Neighbourhoods give the upper bound and six nonneighbours would give the lower bound by the elementary six-vertex Ramsey theorem. The odd degree sum is impossible.

Through $I$ a maximum must use exactly one of $2,3$. Each singleton can be avoided separately with one contact. Requiring both vetoes together fails, even though the two omitted-contact sets $\{1\}$ and $\{4\}$ are disjoint. This violates the proper-subset condition in (2). With just one selected site a single blocker can consume the entire saving. This control concerns the simultaneous veto rule and makes no first-failure claim.

[Checks](tight_order_requests.py) exercise the decoding and the simultaneous veto obstruction. The proofs are symbolic. The remaining limitation is existence of a tight family with useful requests. For example a pair with several internally disjoint short paths need not become distant after a single deletion. The argument does not identify $L(C)$ with $M(C)+1$.
