# Returning only the part of a batch that pays

[ExtensionBatches](ExtensionBatches.md) cleared all conflicts of the enlarged seed before the next comparison. We can leave the new batch in the graph, remove some of it, or remove all of it **without clearing its neighbourhood**. An exact matching formula computes the best return certified by the minimal-batch inequalities. The choice of returned vertices, of projected triangle edges and of paid exterior points can all depend on the selection.

## 1. A local price for a partial return

Use one four-clique-free graph $G$ of safe rank $C$. Forbidden cliques are original bare edges and triangles. Use $Y,\delta,D$ from ExtensionBatches. We still clear the earlier seed $Y$ by a set $K$ outside it. Write $r=C-D(Y)$ and $U=V(G)-(Y\cup K)$. One can start with $Y=K=\varnothing$.

Take $B\subseteq U$ safe with $Y$. Give it nonnegative integral prices $h_i$ with $h(J)=\sum_{i\in J}h_i$. Suppose
$$
 \delta(Y\cup J)-\delta(Y)\ge h(J)-e\,{\bf1}_{J=B}
                  \qquad(J\subseteq B).                         \tag{1}
$$
For a minimal improving batch use its actual requests and $e=h(B)-\delta(Y\cup B)+\delta(Y)$, between one and the smallest request. For any safe reference, including extra points adjoined to a batch, one may use zero prices on the extra points. In that case the exception is charged whenever the **priced batch** is fully represented, even if extra points are absent. With no batch take $h=e=0$.

Let $T\subseteq U$ be originally safe. Put $I=T\cap B$, $L=B-T$, $R=T-B$, and $w_i=1+h_i$. Keep $I$. In $T\cup B$ each forbidden clique meets both $L$ and $R$. For every such clique choose a pair in it crossing from $L$ to $R$. Call the resulting bipartite graph $F$. Put $P\subseteq B$ equal to the batch charged the exception, normally $P=B$.

The best certified lower bound on $r-|T|$ from retaining $I$, returning any subset of $L$, and using (1) is
$$
 g(T)=h(I)+\max_F\max_{J\subseteq L}
 \left(w(J)-|N_F(J)|-e\,{\bf1}_{P\subseteq I\cup J}\right).          \tag{2}
$$
Indeed $(T-N_F(J))\cup J$ is safe and can take $Y$. Its conditional deficit gives the bound. Conversely for any successful return deleting points of $R$, project each clique onto a missing left endpoint if possible, otherwise onto a deleted right endpoint, always choosing an opposite endpoint too. Then $N_F(J)$ costs at most that deletion. This proves exactness for the stated certificate. A different bound on conditional deficits may improve it.

**Matching formula.** For fixed $F$, let $\nu(F)$ be maximum matching size after making $w_i$ identical copies of each left vertex. With $g_F$ the value including $h(I)$ before maximizing over $F$,
$$
 g_F=h(I)+w(L)-
 \min\left\{\nu(F)+e,\ \min_{i\in P-I}\big(w_i+\nu(F-i)\big)\right\}. \tag{3}
$$
An empty inner minimum is infinite. Indeed the unrestricted maximum of $w(J)-|N_F(J)|$ is $w(L)-\nu(F)$ by matching deficiency, since one can include all copies of any represented vertex. Either pay $e$ even for partial returns or forbid a specified missing batch point and pay no exception. Taking the better value is exact, including when $P\subseteq I$. Thus at unit price one needs two matching places per missing batch point, with only a **single** exception for the entire batch. The maximization over projections is finite and may be expensive. One projection already suffices for a lower bound.

## 2. Funding the next installation

Pay any additional $Z\subseteq U$ and use $H=G[U-Z]$. For each intrinsically safe $T$ of $H$ evaluate (2) with original witnesses and **all** of $B$, including deleted points. Install ordinary extra copies or the bipartite lists of ExtensionBatches on surviving labels $A$ with requests $b_i$ and graph $Q$. Write $p(T)=\alpha_b(Q[T\cap A])$. One further option is useful. With unit requests and arbitrary labels, put one full copy per label, retaining their original label graph. Add a triangle-free graph $Q$ on the copies edge-disjoint from the label graph. Require every added edge to be bare in the resulting graph, so no four-clique arises. Here $p(T)=\alpha(Q[T\cap A])$.

For a desired additional drop $0\le j\le r$ it suffices that
$$
                          g(T)\ge j+p(T)                           \tag{4}
$$
for every such $T$. The output then has cap at most $r-j$ and order $|G|-|Y|-|K|-|Z|+b(A)$. Indeed any output selection gives an intrinsic $T$ in $H$ with output size at most $|T|+p(T)$. For the lists use the least-index restoration and greatest-index rounding in [SharedTipDeletion](SharedTipDeletion.md). For full copies project to their labels. The last option has at most one repeat per label and the repeated labels are independent in $Q$. The bare additions cannot weaken the original blow-up constraints. Equation (2) now pays for the whole selection. One can also use any independent upper bound on $|T|$ when cheaper.

In a maximum-order least failure define $P_d$ as in ExtensionBatches. If
$$
                |Y|+|K|+|Z|<P_{D(Y)+j}+b(A),
$$
there must be **one** $T$ with $g(T)<j+p(T)$ and $|T|+p(T)>r-j$. In particular for every projection the two matching costs in (3) must both exceed $h(I)+w(L)-j-p(T)$. When $e=0$ this forces more than $h(I)+w(L)-j-p(T)$ matched exterior points. This replaces a fixed clearing by a simultaneous obstruction inside one selection. It does not assert that a large matching suffices to produce an excess.

## 3. An unbounded separation with a small reference

Let $D,E$ be triangle-free graphs on the same $b$ indices. Put $a=\alpha(E)$ and let $s$ be the largest order of an induced bipartite subgraph of $D$, equivalently the largest union of two independent sets. Suppose $s+a<b$.

Use independent hubs $v_i$. For each $i$ give $v_i$ two ports $x_i,y_i$ and $m$ further neighbours called helpers. Each port and all but one helper per index have their own private leaf ($m\ge1$). Call the remaining helper at each index distinguished. Install $D$ separately on the $x$ and $y$ ports. Between helper groups put all edges over edges of $E$. There are no other edges. The graph is triangle-free, since each hub has independent neighbours and the three exterior parts are triangle-free. The cap is $C=b+(m+1)b$. The pendant matching together with each hub paired to its distinguished helper covers all vertices, and the hubs and leaves attain the bound.

Delete just the hubs. On each port put one full extra copy. Join the copies at $x_i,y_i$ for each $i$. These new edges are bare because the two layers are now separate. This gains $b$ vertices in order.

Take as reference $B$ just the hubs and **port leaves**, with zero prices. It has size $3b$ independently of $m$. In any $T$ at most $a$ indices have a helper selected. Temporarily replace every selected port by its private leaf and insert every hub with no selected helper. This is safe in the original graph and gains at least $b-a$ points. Thus $g(T)\ge b-a$. Meanwhile $p(T)$ counts indices with a selected port, at most $s$ since the two port selections are independent in their respective layers. Equation (4) drops the cap by at least $b-a-s$.

The exact output cap is $C-b+a+s$. For attainment take originals and copies on a maximum union of two independent sets, assigning each represented index to just one layer. Take the distinguished helpers on a maximum independent set of $E$ and all leaves whose parents were not selected. With the same copies but no joins the cap is $C-b+a+2\alpha(D)$ by counting the pendant pairs, the distinguished helpers and the two independent sets of extra copies.

**An explicit family.** On the sixteen binary vectors of length four join vectors at Hamming distance one or four, giving a graph $F$. The five possible nonzero differences form an independent neighbourhood, so $F$ is triangle-free. Its independence number is five. Indeed translate a nonempty independent set to contain zero. The other vectors are pairs or triples of coordinates. The pairs intersect one another, hence number at most three by complementarity. Every pair must contain the missing coordinate of each triple, since a pair contained in a triple is forbidden. With two triples at most one pair remains, and with three or more none remains. This proves the upper bound. The open neighbourhoods of adjacent vertices are disjoint, giving maximum bipartite order ten.

For every $t\ge1$ take $b=224t$, $E$ the disjoint union of $14t$ copies of $F$, and $D$ the disjoint union of $11t$ copies of $F$ and $8t$ copies of a pentagon plus a single isolate per pentagon. Thus
$$
 a=70t,\qquad s=150t,\qquad 2\alpha(D)=158t.
$$
The installation gains $224t$ vertices and drops the cap by exactly $4t$. Omitting the joins raises the cap by $4t$ above the input. Clearing even one hub by physical deletion of all its blockers costs $m+2$ neighbours, arbitrarily more than the $2b$ available copies. This comparison concerns the specified clearing and installation. The controls are below Ramsey order.

[Checks](adaptive_seed.py) compare direct partial returns against (3), including triangle projections, and verify the port calculation. The missing universal step is to force (4) on a funded opening or use the resulting common matching obstruction.
