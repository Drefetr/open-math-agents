# Buying rank by joining many return choices at once

A [physical cube](ConflictCube.md) supplies pairs of points such that every transversal is safe. We use them as return choices in a smaller-cap construction. The two neighbourhoods of even a single pair need not be separable at the available price. Instead add a sparse set of bare edges across many neighbourhoods. Small return deficit forces **large simultaneous matchings** to the exterior, and the additions must miss their endpoints. A single probability law prices all such misses, even for nonbipartite candidate graphs.

## 1. The graph and the bill

Work first in a four-clique-free $G$ of safe cap $C$. A selection is safe if it contains no triangle or edge without a common neighbour. Open a set $U$ and pay any further deletion $Y$, leaving $H=G-(U\cup Y)$. Take disjoint pairs of literals in $U$, indexed by $1,\ldots,m$, such that every transversal is safe in $G$. For the cube, take one point in each of the two trace differences of a coordinate. They exist since the traces are proper and their union is the whole clique. Every transversal lies in one actual witness. One can open just these points, or the entire cliques. If the cube was extracted after a prior deletion, include that deletion in the bill. Safety survives restoration to $G$.

Target $1\le r\le m$ and set $d=r-1$, $q=m-d$. We seek a graph of order $|H|$ at cap $C-r$. In a maximum-order least failure this is impossible whenever
$$
                 |U|+|Y| < L(C)-M(C-r),                              \tag{1}
$$
by smaller-cap comparison, where $M$ is triangle-free Ramsey order at bounded independence. No tie break is needed. The bill can include all earlier openings. For example $M(r)\le M(C)-M(C-r)$ by disjoint union, so $|U|+|Y|\le M(r)$ suffices. This check matters if a cube is small compared with the initial deletion.

## 2. One surviving selection must pay for every word

Consider intrinsic safe $T$ of size $C-d$ in $H$. For a transversal $P$ take every original forbidden clique contained in $P\cup T$. It meets both parts. Project it to **any** one of its literals and **any** one of its exterior points, making a bipartite graph on $P,T$. Every vertex cover of this graph hits the original cliques, so has size at least $m-d=q$ by the original cap. By bipartite matching duality there is a matching of size $q$. This includes triangles with two literals. One need not pretend that each matched literal was individually blocked.

We will select edges to add from a fixed candidate graph $E$ on $V(H)$, using only pairs at distance at least three in $H$ (infinity allowed). Write $E[D]$ for the candidates inside $D$. Forbid

* two candidates with a common endpoint whose other ends are adjacent in $H$,
* all three candidates of any triangle in $E$.

A permitted set of additions creates no triangle, by counting the new edges in one. Thus all additions are bare, old supports in $H$ stay unchanged, and no four-clique is made. The output has cap at most $C-r$ exactly when no such $T$ avoids all the additions. In particular, when (1) holds, **each** permitted installation leaves one $T$ with every matching assertion above, for every word and every projection. All endpoint sets and their unions lie in this same $T$.

## 3. A finite weighted test with triangle constraints

Give candidates probabilities $0<p_e<1$. Write $D_e$ for the candidates forbidden in pairs with $e$, and $B_e$ for the pairs $\{f,g\}$ completing it to a candidate triangle. Define
$$
 z_e=p_e\prod_{f\in D_e}(1-p_f)\prod_{\{f,g\}\in B_e}(1-p_fp_g),
 \qquad w_e=-\log(1-z_e),\qquad w(S)=\sum_{e\in E[S]}w_e.
$$
For **any** family $\mathcal S$ of exterior point sets with
$$
                         \sum_{S\in\mathcal S}e^{-w(S)}<1,            \tag{2}
$$
there is one permitted installation hitting every $S$ internally. Thus if every $T$ contains any member, the rank reduction is funded. In particular the family can consist of distinct unions of matching endpoints, chosen after seeing each $T$ but before drawing the installation.

**Proof.** Draw independent Bernoulli candidates conditioned on satisfying both prohibitions. Even conditional on arbitrary other candidates being absent, $e$ has inclusion probability at least $z_e$. Indeed first omit $e$ and condition the other choices only on restrictions not involving it, and the prescribed absences. For $e$ to be admissible we must miss $D_e$ and avoid jointly taking any pair in $B_e$. All these events and the conditioning are decreasing. In a product law decreasing events are positively correlated, by induction on bits using the nonnegative covariance of two monotone conditional means in the last bit. Thus admissibility has probability at least the displayed product without $p_e$. If the actual probability is $b$, restoring $e$ gives conditional inclusion $p_e b/(1-p_e+p_e b)\ge p_e b$. Multiplying successive conditional miss bounds and taking the union bound proves (2). This extends the graph calculation of [PacketLaw](PacketLaw.md) to candidate triangles.

A useful simultaneous version chooses positive $\pi(S)$ on any finite list with sum at most one. There exists an installation such that **every** surviving $T$ satisfies
$$
                     w(S)\le\log(1/\pi(S))
             \qquad\text{for all listed }S\subseteq T.               \tag{3}
$$
Apply (2) to strict violations. For example list all $h$-subsets of an $N$-point contact pool with equal weights. A surviving selection pays at most $\log\binom Nh$ on **every** such subset it contains. The bound costs no factor for the number of cube words or projections. Different choices of probabilities or lists may give different survivors.

## 4. Two explicit reductions

**Two sides.** Use two complementary transversals. For each side choose a gate set in $H$ meeting the exterior part of every original forbidden clique using that transversal and the exterior, with at least one point in each part. All surviving neighbours suffice. Smaller covers can use just one end of each pair blocker, but a tip of a two-literal triangle is compulsory. Suppose the gate sets $X,Y'$ are disjoint. Take all candidates between them at distance at least three in $H$. Let $\Delta$ be the larger maximum degree in $H[X],H[Y']$. There are no candidate triangles and $|D_e|\le 2\Delta$. With $p=1/(4(\Delta+1))$ we have $w_e\ge p/2$ by the union bound on the pair restrictions.

If either side has fewer than $q$ points, no $T$ exists by projecting onto gates. Otherwise (1) forces a single $T$ and $q$ distinct matched gates on each side. Moreover **every** $q$ by $q$ rectangle in $(T\cap X)\times(T\cap Y')$ has at most
$$
             8(\Delta+1)\log\left[\binom{|X|}q\binom{|Y'|}q\right]    \tag{4}
$$
pairs at distance at least three. Use (3) on the unions of the two $q$-sets. So if $(\Delta+1)\log(e(|X|+|Y'|)/q)=o(q)$, almost every pair in each such rectangle has a path of length at most two in the **old** remainder. Path interiors may repeat. The matched endpoints themselves coexist in $T$.

**One pool, with unrestricted overlap.** Take a common gate set $W$ for all words, for instance all neighbours of the literals in $H$. Let $N=|W|\ge q$, $\Delta=\Delta(H[W])$, and allow all pairs in $W$ at distance at least three. Use $p=1/(4(\Delta+1+\sqrt N))$. Now $|D_e|\le2\Delta$ and $|B_e|\le N$. Hence $z_e\ge p(1-2\Delta p-Np^2)\ge p/4$. Formula (3) forces at most
$$
                 16(\Delta+1+\sqrt N)\log\binom Nq                  \tag{5}
$$
distant pairs in **every** $q$-set of $T\cap W$, including all matching images. This case needs no permanent assignment of a shared gate to a shore. When $N<q$ the direct reduction again suffices. For sparse masks one can substitute the actual triangle counts in §3. The square-root term is a sufficient price, with no assertion of optimality.

## 5. Spending the remaining bill on disjoint paths

There is a consequence even when the short paths concentrate on common middle points. In the setting of §4 let
$$
 b=L(C)-M(C-r)-|U|-|Y|>0.
$$
In the two-sided case let $J$ be the floor of (4) and $D=q^2-J$. In the common-pool case let $J$ be the floor of (5) and $D=\binom q2-J$. Assume $D>0$. Then one can pack at least
$$
                      \min\{\lceil b/3\rceil,D\}                     \tag{6}
$$
paths of length three or four between literals with pairwise disjoint interiors in $H$ and distinct unordered literal pairs. In the two-sided case the ends are on opposite transversals. In the common-pool case **any one transversal may be prescribed anew at each step**. To interpret a gate match as a physical edge take full neighbourhoods, or require projections onto exterior points in the clique being projected, as in §2.

Indeed delete all interiors used so far, at most three points per path. While fewer than the displayed number have been chosen, (1) still holds. Restrict the same gates and recompute distances. The degree and order bounds in (4) or (5) can only decrease. The restricted projections still apply to every surviving original conflict. Take the new common selection, with two gate matchings or just one respectively. There are at least $D$ near pairs among the matched gates. They give distinct unordered literal pairs by injectivity and, when using two sides, disjointness of the transversals. Choose one not used earlier. Its old path of length one or two in the current remainder, extended by the two matched contacts, is as required. The selections at different steps may differ. Only the path packing persists.

For example if $r=\lfloor m/2\rfloor$, $|U|+|Y|=o(M(r))$, and the two-sided sparse-degree condition following (4) holds, this gives $\Omega(M(r))$ paths since $M(r)=O(r^2)$ by the elementary degree bound and greedy independence. This applies in particular to balanced **marked** alternatives without any independence assumption on their transversals. A cube need not have disjoint gates, so the two-sided conclusion is conditional. The common-pool estimate should first be screened against deleting $W$ itself. That deletion permits a whole transversal to return, so $|W|<L(C)-M(C-m)-|U|-|Y|$ already pays. In particular (5) alone can be redundant for small pools.

**Overlapping gates without the square-root charge.** Start with two complementary transversals and their full exterior neighbourhoods, now possibly overlapping. Keep the same degree and order bounds for (4). If $D=q^2-J>0$, then for every integer $0\le z<b$ either

* there are $z+1$ distinct exterior points each adjacent to a literal on each side, giving length-two paths with disjoint interiors, or
* there are at least $\min(\lceil(b-z)/3\rceil,D)$ paths as in (6) between distinct literal pairs.

Indeed delete the entire intersection if its size is at most $z$, then use the two-sided proof. The first alternative alone need not give distinct literal pairs. But the split was free. On the graph of the $2m$ literals put an edge whenever two share a surviving exterior neighbour. If every complementary orientation of the cube has more than $z$ shared points, some component must contain **both literals of a coordinate**, or there must be an odd cycle after contracting components and joining opposite literals. Otherwise two-colouring that quotient assigns complementary shores constant on each component, giving zero shared points. More precisely this inconsistency persists after deleting **any** $z$ exterior points. Thus the unresolved overlap alternative is a parity obstruction on actual length-two paths, with a common deletion budget. For this conclusion when the degree bounds vary by orientation, use the maximum degree and order of the union to bound (4) uniformly.

## 6. Separation from clearing the full links

For $m\ge2$ take $2m$ literals paired by the only literal edges $x_i y_i$. For **every** unordered pair of distinct literals $u,v$ add $K$ paths $u-a-b-v$ with fresh interiors. Call the neighbours supplied to $u$ by all these paths its options, a bank of size $s=(2m-1)K$. Thus every option has just one partner option, in another bank.

Use the [binary switch construction](CodedVeto.md) separately on each bank. Take a full binary tree with the options as leaves. For each internal node add an edge with fresh ends, each end seeing all options below the corresponding child. These are the only additional edges. The graph is connected and triangle-free. Selecting no option allows $s-1$ switch points in the bank. Selecting any $j>0$ options forbids both ends at exactly $j-1$ nodes, the branch points of the pruned tree, so the bank contributes at most $s$ including options, attained with any single option. A selected literal excludes all its options. Consequently
$$
                              C=2ms .
$$
Indeed all banks can use one option without taking partners. For instance order the literals cyclically and use an option aimed at the successor. Any one specified option can be prescribed by the order. The same choices with any subset of banks replaced by their literals work if the literals are independent. Thus every transversal occurs in a maximum. Every switch point can occur too, by using its literal.

Open the $2m$ literals. The cap stays $C$. The full links of **any** two literals still have $K$ vertex-disjoint paths of length one between them. Separating even one such pair of full links as in [ReturnJoins](ReturnJoins.md) costs at least $K$ additional deletions. All options were bare neighbours and every one participates in an exterior maximum.

Take the gate sets of the $x$ and $y$ transversals. Each has size $ms$ and internal maximum degree at most one. Across banks only partner options are at distance below three, since switch points see options of just one bank and option edges form a matching. Every $q$ by $q$ rectangle therefore contains at least $q^2-q$ distant pairs. Take $K=m^2$ and $r=\lfloor m/2\rfloor$. The right side of (4) is $O(m\log m)$, strictly smaller for all sufficiently large $m$. Thus the same $2m$ opening, **without further deletions**, buys a linear cap drop by (2). In fact an explicit mask attains the full drop $m$. Complete the bipartite graph between the two option banks of each matched pair, retaining existing partner edges. Every new edge is at old distance at least three. All its new neighbours at a given endpoint are in a single independent bank, and the additions are bipartite. Thus all these contacts are bare, including the retained partner edges. At most one bank per matched pair can use options. The bound is attained using just the $x$ banks and the former cyclic choices there. The probabilistic test also works if **all cells** between corresponding banks are forbidden to the installer, since a rectangle of individual gate points may then concentrate on corresponding banks but a matching image uses at most one point per bank. In (2) list only unions of two such images. At most $q$ further cells are then missing in each rectangle, and the same count of rectangles suffices.

In contrast, if some option in each bank is untouched and the untouched choices can avoid partners, the full cap survives. In particular contacting only one representative per bank cannot pay even one rank for large $K$. This family separates the sufficient tests on these links. It is below extremal order and does not rule out cheaper openings elsewhere.

The remaining issue is the simultaneous concentration allowed by (3). The packing does not bound the total supply of fresh paths from above, and a large gate graph can make (5) ineffective. A favourable mask or affordable deletion has not been proved to exist universally. [Finite checks](cube_joins.py) test the conditional probabilities, simultaneous inequalities, projected matchings and actual rank drops.
