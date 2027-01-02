# Replacing a marked pair by one repeated row

The examples of [CollectivePrices](CollectivePrices.md) need unboundedly many references for the indicated local copy certificate. **Every one of them admits an order gain and a cap drop by opening just two vertices**, including the version with essential designated pairs. The alternative uses their joint conditional rank directly.

At maximum order this forces continued support beyond the helpers in that example. After clearing cross edges and odd cycles in the private neighbourhoods, the residual price is paid by paths with disjoint interiors. In the sharp case these paths permute an arbitrary prescribed subset of the common tips.

## 1. Repeated rows for a safe set

Use original bare edges and triangles as forbidden cliques in a four-clique-free graph $G$ of cap $C$. Let $J$ be originally safe, $d=C-\max_{S\supseteq J}|S-J|$ over original safe sets, and $\delta=d-|J|$. Pay an additional deletion $Y$ outside $J$ and form $H=G-(J\cup Y)$.

Trace all original forbidden cliques meeting both $J$ and $H$ and contained in their union onto $H$. Discard pair traces bare in $H$. Find an **independent** row $R$ of $H$ meeting every remaining trace. Suppose $H$ has intrinsic rank at most $C-j$ with $0\le j\le d$. Install $d-j$ mutually nonadjacent sites, each seeing exactly $R$. Then
$$
              \text{cap}\le C-j,\qquad
              \text{order}=|G|+\delta-j-|Y|.                       \tag{1}
$$
Indeed no new triangle is made, all site contacts are bare and old safety in $H$ is unchanged. With any site present the exterior selection misses $R$, so can take all of $J$ back in $G$. Its size is at most $C-d$. With no sites use the intrinsic bound.

Choose a maximum-order least failure, then minimize marks at that order. If $J$ meets a marked edge, (1) with $j=0$ requires
$$
                             |Y|\ge\delta+1.                        \tag{2}
$$
Equality of the output order with the input already loses marks. This test uses **all** of the conditional deficit even when $J$ contains adjacent vertices. In particular it needs no partition of the supporting tips between two separate requests.

## 2. A path bound for one marked edge

Fix $J=\{u,v\}$ a marked edge. Write $T=N(u)\cap N(v)$, $t=|T|$, and
$$
 A=N(u)-N[v],\qquad B=N(v)-N[u].
$$
The singleton obligations are $T$ and the original bare neighbours of the respective endpoints in $A,B$. Tips are independent, and no such bare neighbour sees a tip. Once these singletons are met, every remaining pair trace is an edge inside $A$ or inside $B$. Indeed an edge through a bare neighbour is impossible in the corresponding link.

Take **any** deletion $Z\subseteq A\cup B$ clearing all edges across $A-Z,B-Z$ and making both induced graphs bipartite. Fix any bipartitions, denoting their combined shores by $L,R$. All surviving bare neighbours are now isolated in the private graphs and can always be included in the row.

Choose **any** $S\subseteq T$ and temporarily pay $Z\cup(T-S)$. In
$$
                H_0=G-(\{u,v\}\cup Z\cup(T-S))
$$
call a surviving private edge active if it has a tip in $H_0$. The tip need not belong to the private graph. Recompute activity for each $S$.

Build the following directed network.

* Keep private vertices outside $Z$ and two copies $w^+,w^-$ of each $w\in S$.
* For each private edge $lr$, $l\in L,r\in R$, put $r\to l$, and also $l\to r$ if active.
* Put $w^+\to l$ and $r\to w^-$ for the corresponding contacts to $w$.

Let $p(S)$ be the maximum number of vertex-disjoint paths from plus copies to minus copies, counting the two copies separately. Put $\sigma=t-d+1$. As in [CollectivePrices §6](CollectivePrices.md), $\sigma\ge0$ by erasing $uv$.

**Theorem.** In the same extremal graph, simultaneously for all these choices,
$$
                      p(S)\ge |S|-\sigma-|Z|.                     \tag{3}
$$
Each path stays in one private side between its tips. Its first and last private vertices are distinct, and every other private edge beginning with the first has an actual surviving support.

**Proof.** Cut all plus-to-minus paths at cost $p(S)$ by vertex Menger with deletable terminals. Equivalently split each vertex at capacity one, give all other arcs capacity larger than the vertex count, and use integral flow. Delete the cut private vertices and every physical tip with either copy cut. This costs at most $p(S)$ more points. A further loss of support can only remove active requirements.

On surviving private vertices set a bit to one precisely when reachable from a surviving plus copy in the residual network, removing both copies of each discarded tip. Choose a left vertex when its bit is zero and a right vertex when its bit is one. An edge cannot have both ends chosen by $r\to l$. An active edge has exactly one chosen by the reverse arc. A left neighbour of a retained tip is reachable, and a right neighbour cannot be reachable since it would reach a minus copy. So no chosen point sees a retained tip. Add all retained tips and any missing surviving bare neighbours. This is the independent row of Section 1. Formula (2) gives
$$
             |Z|+t-|S|+p(S)\ge d-1,
$$
which is (3). The directed construction is related to [DirectedReturns](DirectedReturns.md), here applied to the actual contacts of a repeated row. It does not assert that a cut of two copies costs two physical tips.

**Consequences.** For $S=T$ the two private graphs together need at least $2(d-1-|Z|)$ nonisolated vertices. In particular, at $d=t+1$ and $Z=\varnothing$, the paths give a permutation of $S$ for every $S$, each tip used once as a start and once as a finish. For $S=\{w\}$ this forces an odd cycle through $w$ in one endpoint link. Its length is at least five by four-clique exclusion. The required alternating supports survive removal of **all other common tips and both endpoints**. The individual cycles need not be disjoint. The permutation for the full set may have nontrivial cycles.

**A simultaneous orientation bound.** For a tip $w$ let $c_w$ count the private connected components that it meets, including isolates. Ignore tips meeting both shores of a single component. Then
$$
                \sum_{w\ {\rm not\ ignored}}2^{-c_w}
                            \le \sigma+|Z|.                         \tag{4}
$$
Indeed flip the two shores of each component independently by a fair coin. A counted tip has no outgoing arc from its plus copy with probability $2^{-c_w}$. For every orientation at most $\sigma+|Z|$ tips can fail to start a path by (3) on $T$. In particular, unless the slack pays for them, tips must have many independent choices of component or meet both shores of one.

There is also an obstruction on the tips themselves. Make a digraph on $T$ with $w\to w'$ if the full network has a path from $w^+$ to $(w')^-$. The network for a subset can only lose arcs. For any $S$, collapse the paths in (3) to arcs. There are at most $\sigma+|Z|$ open chains including isolated vertices, since indegrees and outdegrees are at most one. Thus every acyclic induced subset (counting loops as cycles) is covered by at most this many directed paths in the full tip digraph. The arcs of its cover have internally disjoint physical realisations in the network for the subset itself.

## 3. Repairing the whole previous family

Use [CollectivePrices §§3–6](CollectivePrices.md) including either choice about the helpers. For any index $i$ open just $u_i,v_i$. Here $d=a+1$ since requiring both loses exactly $a-1$ places from the maximum. In the remainder take the row
$$
               A_i\ \cup\ \bigcup_{q=1}^b X_i^q\
                    \cup\ \{u_j:ij\in E(K)\}.
$$
It is independent. The last group is independent by triangle-freeness of $K$ and its vertices do not see the options at $i$. The row contains all common tips and bare neighbours. Every other mixed constraint touches a public point in $A_i$, including the triangles at the two helpers if installed. So the row suffices without any additional deletion.

The remainder has intrinsic rank exactly $C-1$. The local bound at index $i$ falls from $a+1$ to $a$. If both $x,y$ are selected all public points are absent and the gate count also fits the reduced bound. All other pair bounds persist. For attainment take the public maximum using $y$ and all $v_j$, omitting $v_i$. Public contacts to $y$ retain support at $x$ and all selected gate contacts retain their other gate as support. The leaves used in the helper version cause no conflict.

Thus (1) with $j=1$ installs $a$ sites, giving cap **exactly** $C-1$ and order $|G|+a-2$. The gain is larger than the earlier $a-2k-1$, with a smaller cap drop. The failure of the averaged price on that fixed large opening does not obstruct this alternative. In the helper version each spoke has an alternate support, but the private helpers have no onward private edges. Indeed the private graphs are edgeless, violating (3) with $Z=\varnothing$.

[Finite checks](pair_relays.py) test cut extraction and the repair. This is a paper argument. The unresolved issue is to overcome the path systems or the cost of making the private sides bipartite in an actual least failure.
