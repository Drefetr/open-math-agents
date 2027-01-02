# Replacing pivots when all pairs share neighbours

A common neighbour forbids a new bare edge between two retained pivots. Open the pivots instead. Keep disjoint parts of their tests and let the **same exterior selection** decide how much of the omitted testing actually matters. Five groups suffice to force a linear simultaneous loss in a maximum-order graph. The exact site count for this design comes from a small covering LP with one rounding step.

## 1. Local prices from the original graph

Let $G$ be four-clique-free of safe rank $C$. Safety excludes triangles and edges with no common neighbour, in the indicated graph. Take independent pivots $A$, $|A|=t$, and a further deletion $Y$ disjoint from them. Write $H=G-(A\cup Y)$. Fix disjoint packets $P_a\subseteq V(H)$ with independent union. For $B\subseteq A$ put
$$
 r(B)=C-\max\{|T|: T\text{ safe in }H,\quad T\cap\bigcup_{a\in B}P_a=\varnothing\}.
$$
The avoidance is measured in $H$, without recomputing support after excluding the packets.

For such a $T$ let $\lambda(B,T)$ be the minimum cost of dropping points of $T$ and omitting labels of $B$ to make the remaining union safe in **$G$**, at unit cost per point or label. Equivalently cover the active original forbidden cliques in $B\cup T$. Each has one label and one or two points, since $T$ was originally safe and $A$ independent. Thus
$$
 r(B)\ge |B|-\max_T\lambda(B,T).                                      \tag{1}
$$
Indeed the returned set has size $|T|+|B|-\lambda(B,T)$. As in [SharedBlockers](SharedBlockers.md), project each active clique to its label and one of its points. The least matching number over projections equals the cost by bipartite covering, since a cover of the original cliques permits projecting towards its covered points. In particular a lower bound on the cost forces a matching for **every** projection on this one $T$.

## 2. Exact replacement count

Index modulo five. Partition $A$ into $A_i$. A site of type $i$ requests $B_i=A_{i-1}\cup A_{i+1}$, seeing precisely the packets requested. Use $n_i$ independent sites of that type and join consecutive types completely. All new edges are bare, because the template is triangle-free, consecutive requests disjoint and the packet union independent. Old supports in $H$ are unchanged.

Write $a_i=r(B_i)$ and $b_{ij}=r(B_i\cup B_j)$ for distinct nonconsecutive types. The exact maximum total site count at cap at most $C$ is
$$
 \boxed{\quad \left\lfloor\min\left\{\min_{\mathcal D}
 \sum_{D\in\mathcal D} c_D,\ \tfrac12\sum_{ij} b_{ij}\right\}\right\rfloor .\quad}       \tag{2}
$$
Here take the lesser of the minimum cover cost and the half sum. Cover the five types by singletons of cost $a_i$ and nonconsecutive pairs of cost $b_{ij}$, allowing overlap. The half sum runs over all five such pairs.

Indeed an exterior can accompany sites of at most two types. All sites of each used type can be taken together. Hence the exact conditions are
$$
 0\le n_i\le a_i,\qquad n_i+n_j\le b_{ij}.
$$
Even if a type is empty its pair bounds follow from monotonicity. The real LP maximizing the sum has the fractional cover dual. Here are details of its integrality exception. At an extreme dual solution the positive columns restricted to tight rows are independent. A proper subgraph of the pair cycle is bipartite, so its incidence matrix with singleton columns is totally unimodular (negate one shore, then expand any minor along a sparse column or use zero column sums when every column has two entries). This gives an integral cover. With all five pairs positive there is room for no other column, all rows are tight and each value is one half.

At a primal extreme point the same minor argument on tight constraints gives integers unless all pair constraints are tight. Then any nonintegral solution has five half-integral coordinates with fractional part one half. Round two nonadjacent coordinates in the **constraint cycle** up and the other three down. All bounds hold and the sum is floored. This proves (2). The optimisation uses ten prices, whose evaluation can itself be hard.

Let $k=L(C)-|G|$ for maximum possible order $L(C)$ at this cap. The answer cannot exceed $t+|Y|+k$. At maximum order with marks minimized it must be strictly below $t+|Y|$ if the opening touches a marked edge, because no new marks are made. The same comparisons apply at a least failure $L(C)>M(C)$, where $M$ denotes triangle-free Ramsey order.

**One simultaneous witness.** Take $t=5m$, equal groups, $k=|Y|=0$ and an opening touching a mark under the tie break. For *every* partition some $B$ of two or three groups has a safe avoiding $T$ with
$$
 \lambda(B,T)\ge m+1,\qquad |T|\ge C-|B|+m+1.                       \tag{3}
$$
Otherwise all prices are at least $|B|-m$ by testing the maximizing selections, so $n_i=m$ works. Equivalently, a violated bound at that vector gives (3) directly. Without the tie break, setting one multiplicity to $m+1$ and the rest to $m$ still forces loss at least $m$ on one selection. No aggregation of matching edges across different maximizing selections is valid. Formula (2) can improve this uniform test by reallocating sites.

## 3. A separation with live triangle blockers

For arbitrarily large $t$ the following connected controls have every vertex in a maximum, even a maximum avoiding all pivots exists, and every pivot pair has at least $K$ common neighbours for arbitrarily large $K$. Yet replacing the pivots gains a superlinear number of vertices. These controls are below extremal order.

Take a triangle-free graph $D$ on $t\ge3$ indices. Orient the complete graph on the indices with both signs at each index (start with a directed Hamilton cycle). Use $K>t$.

* Take independent pivots $i$. For each arc $i\to j$ add $K$ independent points $X_{ij}$ seeing both pivots. At each index take two independent sets $Y_i^+,Y_i^-$ of $K$ helpers each, seeing pivot $i$. Join $X_{ij}$ completely to $Y_i^+$ and $Y_j^-$. Join same-sign helper sets completely along $D$.
* For each index and sign add $K$ tips seeing that entire helper set and all its assigned arc points. Give every tip and every helper except one distinguished $y_i\in Y_i^+$ at each index its own pendant leaf.
* Give $i$ a private neighbour $p_i$ and add a path $p_i-f_i-g_i-y_i$ with fresh interior. For each $j\ne i$ and sign give $i$ another $K$ neighbours each seeing all of $Y_j^\pm$ for that sign and each having its own leaf. Use $p_i$ and these latter neighbours as $P_i$. There are no other edges.

Same-sign helper joins are bare. No arc point serves the same sign at both ends, and no packet point sees two helper sets. The only triangles use an arc point, an assigned helper and either its pivot or a corresponding tip. This also excludes four-cliques. All path edges and pivot to packet edges are bare.

Write $x$ for the total number of arc points and $l$ for the number of leaves. The exact cap is
$$
                              C=x+l+2t.
$$
The leaf pairs pay at most $l$. At each index the pivot and $p_i$ pay at most one, as do $f_i,g_i$. If a whole arc bundle is absent, its loss pays even all $t$ distinguished helpers. Otherwise selecting $y_i$ excludes pivot $i$ by an outgoing triangle, and the remaining four path vertices give at most two. Equality uses all arc points, leaves, pivots and one interior per path. Replacing every pivot by $p_i$ and using $g_i$ gives equality also in $H=G-A$. Every tip can replace its leaf in the first maximum. For a helper at $i$ switch just that pivot to $p_i$, keeping the arc points and taking no tips. For a nondistinguished helper replace its leaf and use $g_i$. For $y_i$ use neither interior. Each extra packet neighbour can replace its leaf in the all-$p_i$ maximum. This accounts for every vertex.

**What stalls on this opening.** Even after fewer than $K$ exterior deletions, [CoverGain](CoverGain.md) has no legal pivot edge, and its conditional deficit is zero. In [SafePivotBlocks](SafePivotBlocks.md) no two pivots can be in one block. Indeed for $i\to j$ the mandatory bare packet points of $i$ exclude every surviving $Y_j^-$ helper from the independent row union, and those of $j$ exclude $Y_i^+$. Both rows must then take every surviving $X_{ij}$ point, since each corresponding helper edge still has an exterior tip. This violates disjointness. No pivot is unconditional. These comparisons concern the specified pivots and methods only.

**What pays.** In any safe $T$ of $H$ avoiding the packets for $B$, omit from $B$ just the indices with a selected helper. All other labels return, since every remaining triangle blocker needs a helper. The two signs separately occupy independent sets of $D$. Thus $\lambda(B,T)\le s=2\alpha(D)$ simultaneously for each request, independent of $K$. Some loss is real. On an independent set $I$ of $D$ use $y_i,f_i$ instead of $p_i,g_i$ in the all-$p_i$ maximum. This still has size $C$ in $H$ and misses all packets of $I$, hence $\lambda(I,T)=|I|$. The arc edges to helpers retain actual tips after opening.

For $s=o(t)$, taking $5\lfloor t/5\rfloor$ positions and leaving any extras unused already allows $\lfloor(3\lfloor t/5\rfloor-s)/2\rfloor$ sites per type by (1). For a superlinear gain apply [SurplusGroups §2](SurplusGroups.md) directly. For clarity, take a triangle-free $B'$ with maximum independent set of size $b$ and $q$ remaining vertices. Use $\lfloor(t-qs)/b\rfloor$ copies of those $q$ vertices. Each copy has its own $b$ labels, requested according to adjacency to the independent set. Additionally give each of the $q$ types its own $s$ labels reused across copies. Adjacent requests are disjoint. Every nonempty independent site selection of size $j$ requests at least $j+s$ distinct labels, by maximum independence in each copy. Thus (1) pays for it.

For a self-contained choice, on $n$ points take edges independently with probability $n^{-3/4}$. Expected triangles are $O(n^{3/4})$ and the expected number of independent sets of size $\lceil n^{0.9}\rceil$ tends to zero by the binomial bound. With positive probability there are fewer than $n^{0.9}$ triangles and no such set. Delete one edge per triangle, increasing independence by at most one per deletion. Use this construction at $n=t$ for $D$ and $n=\lfloor t^{1/20}\rfloor$ for $B'$. Then $qs=o(t)$ and $q/b=\Omega(t^{1/200})$, giving $\Omega(t^{1+1/200})$ sites.

[Finite checks](pivot_cycle.py) compare (2) with integer enumeration, check installed caps directly on small graphs and verify the triangle lists and covering maxima on two controls. They do not enumerate maxima of the large controls or certify the asymptotic argument.

The open step is to find packets with sufficiently small **simultaneous** loss in an extremal graph. High multiplicity of retained common neighbours and failure of full private testing alone cannot preclude this recovery.
