# Pricing pivot interference on exact maxima

[Pivot rows](PivotRows.md) reserved the entire neighbourhood of a deleted pivot. Its length-three paths could involve points irrelevant to the old selections. Here each colour needs only a row blocking certain **exact maximum sets**. It can be chosen after a common payment and trimmed again after an individual payment. If all such choices fail, a matching of interfering paths can be decorated by distinct private exact exteriors.

There is a tradeoff in hypotheses. For the two-site part we use a small **global** family of exterior patterns. The full pivot construction could instead count just patterns through a pivot. Here the exact witnesses omit their pivot. The two conclusions need not use the same selections.

## 1. Statement

Take a four-clique-free $H$ of safe rank at most $c$. Safety forbids bare edges and triangles in $H$. Let $E$ bound the possible net order gain at cap $c$. Use $H=G-Y$, $c=C$, $E=|Y|$ at maximum order, or $c=s(H)<C$, $E=M(c)-|H|$ by smaller-cap comparison. Put
$$
 d=c-\max_{S\ni x}|S|,\quad N=N_H(x),\quad L=H[N],\quad O=V(H)-(N\cup\{x\}).
$$
Let $\mathcal U$ be the restrictions to $O$ of inclusion-maximal safe selections of deficit below $d/4$. Each such selection misses $x$. For $U\in\mathcal U$ put
$$
 A_U=\{v\in N:U\cup\{v\}\text{ safe}\}.
$$
Then $|A_U|>3d/4$ since $U$ can take $x$. Its conditional graph $F_U$ on $A_U$ consists of the link edges with a tip in $U$. A completion avoiding $x$ is precisely an independent set in $F_U$, by [conditional rank](ExteriorTraces.md#2-the-conditional-rank-calculation).

A site on a subset of a neighbourhood **blocks** an old selection when the selection contains a row isolate or both ends of a row edge. A link row blocks an exact exterior $U$ if it blocks every safe $c$-set with that exterior. Call the exterior hard if fewer than $\epsilon d$ disjoint link rows of size at most $b$ block it, and write $\mathcal H$ for all safe $c$-sets with hard exterior. Use only attained exact exteriors in this definition.

Fix $A,R,D,b,\epsilon$ with $b$ a positive integer, $R\ge0$, $\epsilon>0$. Suppose $E\le Ad$, $\Delta(L)\le D$, and $d$ is sufficiently large. There exist positive $\delta,\gamma$ depending only on the fixed parameters with the following property. Unless $|\mathcal U|\ge\exp(\gamma d)$, take **any common payment** $Z$ of at most $Rd$ old points. For all but $O(c+c^2/d)$ pivots $p\in O$, simultaneously for every row $J\subseteq B_p=N_H(p)\cap O$ satisfying
$$
                 |N_H(J)\cap A_U|\le\delta d\quad(U\in\mathcal U),       \tag{1}
$$
the family
$$
 \mathcal H_p(J)=\{T\in\mathcal H:T\cap(Z\cup\{p\}\cup (N_H(p)\cap N))=\varnothing,
                         \ J\text{ does not block }T\}
$$
has transversal number **greater than $2\delta d$**. The exceptional pivots can depend on $Z$. For the original cap and $|Y|=O(d)$, [Ramsey order](https://arxiv.org/abs/1302.6279) makes the exceptional fraction $O(\log(2C)/d)$, vanishing when $d/\log C\to\infty$.

The quantifiers permit different exposure allowances for different patterns. For example prescribe $X_U\subseteq A_U$ of size at most $\delta d$ separately for every $U$. Retain in $J$ every point of $B_p$ whose neighbours inside each $A_U$ belong to $X_U$. In each surviving maximum **every** bare singleton or triangle pair blocking insertion of $p$ then touches a point outside $J$. Otherwise its singleton is isolated or its pair enforced in $J$. Such a point has a path back to a first contact outside some prescribed allowance. The pattern witnessing this path need not be the surviving maximum's exterior.

## 2. Proof by simultaneous installation

Choose $\sigma=1/(4(1+D)^4)$ and $\beta=\sigma/8$. Use a triangle-free template of order $m=\lceil(A+R+2)d\rceil$, independence at most $\beta d$, and maximum degree bounded in terms of $A,R,D$, as constructed in [PairedSites, Section 3](PairedSites.md#3-simultaneous-construction). Fix a proper colouring with at most $q$ colours, $q$ a constant. Choose $\delta$ so
$$
      (3q+\tbinom q2)\delta<1/2,\qquad q(D+1)\delta<1/8,\qquad
      q\delta<\epsilon/2.
$$

If too many pivots fail, greedily choose one failing pivot $p_i$ per colour with $|N_H(p_i)\cap N|\le\delta d$ and pairwise codegrees at most $\delta d$. Indeed every degree is at most $c$ by neighbourhood safety, and the sum of codegrees against any fixed vertex is at most $c^2$. Thus at most $c^2/(\delta d)$ choices are screened out initially and at most $1+c+c^2/(\delta d)$ at each step even if we insist on independence. For each colour take a failing row $J_i$ and a transversal of size at most $2\delta d$ of its residual family.

Pay once for $Z$, the pivots, their neighbours in $N$, the chosen transversals and every pairwise intersection of pivot neighbourhoods. This union $P$ has size at most $Rd+q+d/2$. On $H-P$ give each site of colour $i$ the fixed contacts $J_i-P$. Every remaining old hard $c$-set is blocked by each of these rows. Indeed a blocker in $J_i$ for a set avoiding $P$ remains intact after restriction. We do not require the pivot itself to be insertable in smaller selections.

For all sites use random additional contacts in the common domain
$$
                W=N-\bigcup_i N_H(J_i).
$$
This domain misses at most $q\delta d$ points of each $A_U$, regardless of the total number of removed points. It is anticomplete to every fixed row. Use the independent fair-bit rule from PairedSites on $W$, assigning a point to a site if its bit there is one and its bits at all adjacent sites are zero. Finally restrict to surviving points. Adjacent sites have disjoint rows, every original bare edge stays bare if retained, and no four-clique appears. Supports of the original two row parts were the pivot and $x$ in $H$, even when deleted. All old selections are tested in $H$.

For clarity there are two simultaneous probability requirements.

* **At least two sites.** For each $U$, discard the missing points of $A_U$ and their conditional neighbours. More than $d/2$ centres remain with their conditional closed stars in $W$. Choose $\lfloor\sigma d\rfloor$ at mutual link distance at least five. A nonadjacent pair of sites can isolate the centre in the first row and all its conditional neighbours in the second, with constant probability on the radius-two ball. Absent paid points need no exclusion. Trials are independent over centres. The [pair argument](PairedSites.md#3-simultaneous-construction) applies unchanged: every pair succeeds on a positive fraction of centres, covering small independent selections. Linear-size selections have linearly many pairs at mutually disjoint template neighbourhoods, so missing half the centres costs $\exp(-\Omega(d^2))$. For sufficiently small $\gamma$ the union bound works over the patterns and selections. If the old part extended to a maximal selection with exterior $U$, its link part lies in an independent set of $F_U$. Each excluded star permits adding its centre in this conditional comparison. This pays the full site count.
* **One site and an easy exact exterior.** Restrict each of $\epsilon d$ disjoint blocking rows to $A_U$ first. Any witnessed isolate or pair in an exact completion survives this restriction. At most $q\delta d$ rows meet $A_U-W$, leaving at least $\epsilon d/2$. Greedily keep a linear number with disjoint closed link neighbourhoods, since each row eliminates at most $b(1+D)^2$ candidates. At each site each retained row has constant probability of being installed with all its external link neighbours excluded. These trials are independent and survive the fixed anticomplete contacts. Restricting to unpaid points preserves any blocker for a surviving selection. Failure costs $\exp(-\Omega(d))$, enough for all sites and exteriors upon decreasing $\gamma$.

The only other possible excess uses a single site with an old hard $c$-set, already blocked by the fixed row. The gain is at least $m-|P|>Ad$, impossible. This proves the simultaneous price.

## 3. Paths with private exact witnesses

Fix a nonexceptional pivot after the common payment. Further pay an arbitrary set $P_0$ of at most $\delta d$ points. Consider the hard $c$-sets avoiding $Z,P_0,p$ and $N_H(p)\cap N$. Choose any inclusion-minimal row $J\subseteq B_p$ blocking all of them. Such a row exists: the whole $B_p$ works because otherwise $p$ can be inserted, contradicting the cap. The family is nonempty by Section 1 with the empty row. No monotonicity under enlarging a row is needed.

For each $y\in J$ pick a private $T_y$ unblocked by $J-\{y\}$. Thus $y\in T_y$ and every blocker in the full row for $T_y$ contains $y$. This includes new isolates caused by trimming. One exterior can serve at most two $y$'s, since $J$ lies outside the link, blocking depends only on the exterior, and any one blocker has size at most two. One may instead minimize using only original bare singletons at $p$ and pairs completing triangles there. The same argument then gives private witnesses for those original constraints, although the row after removing $y$ might still block via a new isolate.

For **every** $D_0\subseteq J$ of size at most $\delta d$, some $U$ satisfies
$$
                   |N_H(J-D_0)\cap A_U|>\delta d.                    \tag{2}
$$
Otherwise $J-D_0$ satisfies (1) and $P_0\cup D_0$ meets its residual family, since every blocker survives on sets avoiding $D_0$. This contradicts Section 1. In particular the obstruction persists after the witnesses and the minimal row have already been chosen.

By bipartite matching duality there are more than $\delta d$ disjoint edges between $J$ and $\bigcup_U A_U$. Otherwise the cover on the $J$ side could be used as $D_0$ and the other side would bound (2). Keep at least half to obtain internally disjoint paths $x,v,y,p$ with **distinct hard exact exteriors** at the $y$ ends. The $v$ ends have individual availability witnesses which may differ. If $vy$ is bare, the private exterior for $y$ cannot certify availability of $v$. Unlike [the full pivot result](PivotRows.md), we do not claim the availability witnesses contain $p$.

## 4. An arbitrary incidence control

Take the [vertical-pair control](PairedSites.md#5-the-obstruction-to-bounded-rows-is-real) on $r\ge2$ odd cycles of length $l\ge5$, joined by single bridges. Recall that its link has two copies of this base graph with equal-bit edges and vertical pairs. The centre is $x$, and each vertical edge has $r+1$ independent private tips. The original cap is $c_0=rl(r+2)$ and the deficit is $r-1$. Every maximum uses all the tips and one endpoint per vertical pair. Any blocking link row for that exterior has size at least $2l$.

Choose one vertical pair on each cycle away from the bridge endpoints. These pairs have no interpair edges. For an arbitrary incidence relation between $k$ labels and these $r$ pairs, make independent points $y_i$ adjacent to both ends of precisely their incident pairs. Add $p$ adjacent just to the $y_i$. Add $k$ disjoint bit edges, and join $y_i$ to endpoint one of bit $i$ and endpoint zero of each other bit. No other edges are added. There is no four-clique. The incidence contacts create only triangles on vertical edges. All bit edges, label-bit edges and pivot contacts are bare.

The new vertices contribute at most $k+1$ points. With no label take $p$ and one endpoint per bit. With one label take the unique compatible bit word. With two or more labels, exactly the coordinates indexed by the chosen labels have both endpoints forbidden, so the total is at most $k$. Each optimum works with every old maximum since its vertical pairs were already restricted. The old bound also holds with $x$ required, giving new cap $c_0+k+1$ and unchanged deficit.

All exact exteriors remain hard for $b<2l$ because all old bit assignments on the vertical pairs are still possible. On excluding $p$ the unique blocking subrow of $B_p$ is the full label set, each $y_i$ with its own private exterior. All link points remain individually available. The incidence between this row and the available link can therefore be prescribed arbitrarily on the chosen pairs. Even a large private matching alone cannot establish resistance to common payment. Any one original private tip meets every maximum, and the original cycle construction still gives recovery by ignoring the added vertices (they contribute at most $k+1$). This control is below Ramsey order.

[Checks](private_pivot_rows.py) verify the selector calculation, traces, private witnesses and a simultaneous construction with trimmed rows. The remaining gap is to force a cheap, low-exposure row after payment, or exclude the alternative of exponentially many exterior patterns. Neither the unrestricted comparison nor an unconditional large deficit follows here.
