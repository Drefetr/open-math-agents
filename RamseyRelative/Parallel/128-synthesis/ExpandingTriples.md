# Recovering deleted vertices from expanding triples

This is a conditional order gain in the **original** safe-rank problem. Given a deletion of $k$ vertices, it installs $k+1$ extra vertices without increasing the cap when the relevant pairs in near-maximum selections are sufficiently sparse. Both alternatives of [TwoScales](TwoScales.md#1-statement) supply the triples. No safety calculation takes place in the residual graph.

At maximum order this forces many actual near-maximum traces after every deletion, or concentration of their pairs on a substantial part of the residual graph. The proof does not establish that a profitable deletion always exists.

## 1. The finite recovery test

Let $G$ be four-clique-free of safe rank at most $C$. Delete $Y$ of size $k\ge1$ and write $H=G-Y$. Recompute all conflicts in $H$. A safe set avoids bare edges and triangles. Every intrinsically safe set of $H$ is originally safe. Write $\partial S=C-|S|$ for such a set.

Choose $1\le d\le k$ and a region $W\subseteq V(H)$ meeting no safe selection of deficit below $d$. Put
$$
 k+1=3da+r,\quad 0\le r<3d,\qquad
 m=\lceil(k+1)/d\rceil,\qquad B=2da+\min(r,2d).
$$
Join two distinct vertices of $W$ in a graph $P$ if some **one** intrinsically safe $S$ of $H$ with $d\le\partial S<B$ contains both. One can use only inclusion-maximal safe sets since enlarging a set meeting $W$ preserves the deficit interval down to $d$. These are pair constraints, including pairs that are nonedges in $G$.

Suppose there are $m$ vertices independent in $P$, grouped into $a$ full triples followed by $\lceil r/d\rceil$ further vertices. Each full triple, and the final group if it has three vertices, must contain an original bare edge or be an original triangle. Then **order $|G|+1$ is attainable at cap $C$**.

Indeed give every vertex of the full triples $d$ extra copies, and distribute $r$ further copies among the last group with each receiving at most $d$. Make each fibre independent, with complete adjacency between fibres precisely on edges of $H$. This is the [independent-class construction](CommonRequests.md) on the actual remainder. Every clique projects injectively to a clique. An edge of the output lies in a triangle exactly when its projected edge does, since every fibre is nonempty. Thus its safe rank is precisely
$$
                  \max_{S\text{ safe in }H}\left(|S|+\sum_{x\in S}w_x\right), \tag{1}
$$
where $w_x$ counts extra copies. A selection meeting the chosen vertices has deficit at least $d$. Below $B$ it can take copies from only one chosen vertex, paying at most $d$. At deficit at least $B$ it can take at most two vertices of each triple, paying at most $B$ altogether. Hence (1) is at most $C$. The order is $|G|-k+(k+1)$. No edge deleted with $Y$ is reinstated.

## 2. Obtaining the sites from expansion

Fix $0<\eta<1/2$ and assume $n=|G|\ge M(C)$, rank $C$, and $C$ sufficiently large. Use **one** graph $R$ from [TwoScales](TwoScales.md#1-statement) with region fraction $\eta$, exponent $1/2$ and $A=2$. Put $g=\log C/\log\log C$. Let $K,\beta$ be its constants.

Suppose $|W|\ge2\eta n$. The following conditions suffice for the gain of Section 1:
$$
 |E(P)\cap E(R[W])|\le\beta nC,\qquad
 m(\Delta(P)+1)\le\eta n. \tag{2}
$$

At each step exclude the earlier chosen vertices and their $P$-neighbours. With $j$ sites still needed the remaining region has size at least $\eta n+j(\Delta(P)+1)$. Delete all $P$-edges from the remaining part of $R$ for purposes of **finding** a triple. The first condition pays for these deletions in TwoScales.

* If the resulting $J$ is triangle-rich, take any of its triangles. All three sides avoid $P$, and this is an actual triangle of $H$.
* If $J$ is originally bare, take any edge $xy$. It stays bare in $H$, so $xy$ never belongs to $P$. If $j\ge3$, pick any third vertex in the region outside the two closed $P$-neighbourhoods. The size estimate guarantees one. This freedom avoids any need to reach the third vertex by a short path in $J$.

Use any required part of the final group. This constructs all sites on the same $H$, even if the two alternatives occur at different steps. Only $Y$ is removed from the host. The proof uses the robust supply of conflicts in large regions of the expanding graph. It needs no quantitative expansion factor.

## 3. A consequence for every deletion at maximum order

Now let $G$ have [maximum order](DistanceRecovery.md#1-which-extremizer) $L(C)$ at cap $C$. For every $Y,d$ as above and every eligible $W$ of size at least $2\eta n$, (2) must fail. In particular, if $m\le3$, either more than $\beta nC$ residual edges in $W$ each have both endpoints in some near-maximum trace, or some point has $\Omega_\eta(n)$ distinct partners in such traces. This concerns the entire interval $[d,B)$ in a single remainder.

There is a local form for $1\le k\le C$. Let $\mathcal F$ be **any** family of intrinsically safe sets of $H$ of deficit in $[d,B)$ which covers all co-occurring pairs of the eligible region
$$
 Z=\{x\in V(H):\ \text{every intrinsically safe set containing }x
                         \text{ has deficit at least }d\}.
$$
For example take the inclusion-maximal ones. Put
$$
 u=\min(g,n/(mC)).
$$
For a constant $c_\eta>0$, fewer than $2\eta n$ vertices of $Z$ can occur in fewer than $c_\eta u$ members of $\mathcal F$.

Otherwise let $W$ consist of these low-incidence vertices. Each has fewer than $c_\eta u C$ partners in $W$. For any trace $S$ in the family, $S\cap W$ is triangle-free in $G$ and has size at most $C$. Hence every residual edge there has internal codegree zero. The second bound of TwoScales gives
$$
 |E(P)\cap E(R[W])|
 \le\sum_{S\in\mathcal F}e(R[S\cap W])
 \le (KC/g)c_\eta u|W|.
$$
Choose $c_\eta$ below $\beta/(2K)$ and $\eta/2$. Since $m\le C+1=o(n)$, both parts of (2) follow, a contradiction. The finite test and (2) themselves have no restriction $k\le C$. The local conclusion has order $g$ for $m=O(\log\log C)$, since $n=\Omega(C^2/\log C)$. Taking $d=1$ applies directly to vertices absent from every intrinsic selection of size $C$ after deletion, with $B=\lceil2(k+1)/3\rceil$.

**Bare alternative.** If every region of size at least $\eta n$ in $Z$ contains an originally bare edge, the same proof gives $u=n/(mC)$ without the logarithmic truncation. Simply use the bare step throughout, with no residual edge budget. In particular this holds on triangle-free hosts by TwoScales.
More generally take $W$ satisfying the size and degree conditions alone at maximum order. Run the greedy procedure accepting either an original bare edge or a $P$-independent residual triangle whenever possible. It must stop early. The remaining region has at least $\eta n$ vertices, no original bare edge and every residual triangle meets $P$ in an edge. TwoScales forces more than $\beta nC$ residual edges there in $P$.

## 4. An unconditional finite limit on individual deficits

Write $a_x$ for the minimum intrinsic deficit of a selection of $H$ containing $x$. For every bare edge $xy$ of $H$ one has $a_x+a_y\le k$ at maximum order. Otherwise give its ends $a_x,a_y$ extra copies in (1). At most one end is usable. For a triangle of $H$, write its three deficits in increasing order $a\le b\le c$. Then
$$
           c+\min(a,\lfloor b/2\rfloor)\le k. \tag{3}
$$
Indeed put $t=\min(a,\lfloor b/2\rfloor)$ and give the three vertices $t,t,c-t$ extra copies respectively. Any safe selection taking the third has deficit at least $c$ and takes at most one other vertex of the triangle. One taking the first two has deficit at least $b\ge2t$. Singletons also fit. Apply (1).

Consequently the vertices with $a_x\ge\lceil2(k+1)/3\rceil$ form an intrinsically safe set in $H$, of size at most $\max(0,C-\lceil2(k+1)/3\rceil)$. In particular the region where the two largest balanced weights would fit automatically is already small. The pair test addresses lower deficits. These finite conclusions need no asymptotic input.

## 5. Why the third site and the pair test matter

Take a path $x,y,z$ or a triangle on the same centres. Attach $d+1$ private leaves per centre, $d\ge1$. This is $H$. All leaves together give rank $C=3(d+1)$, since taking a centre loses its leaves. Make $G$ by adding $d,d,d-1$ independent copies of the centres as in (1). The rank stays $C$. Delete those copies, so $k=3d-1$, $m=3$, $B=2d$. Any two centres together cost at least $2d$ in deficit. Returning $d$ copies at each centre gains one vertex. No two sites can supply this gain by (1), since each centre alone costs exactly $d$ and leaves have zero slack.

Now identify one leaf of $x$ with one of $z$ in the path example. The leaf set has size $C=3(d+1)-1$. Its only saving for selections of centres is one shared exclusion when both ends are present. Thus $G$ with the old copies still has rank $C$, but $x,z$ together have deficit $2d-1$. They form the only edge of $P$ on the centres. Giving each centre $d$ extra copies exceeds the cap by one. These controls test the finite mechanism only.

This is a recovery mechanism with a specific obstruction. The obstruction may hold, and if most vertices already occur at deficit below $d$, there need not be a large eligible region. The general comparison remains open. [Checks](expanding_triples.py) test the projection with changing bare edges, the deficit interval and the two kinds of triples.
