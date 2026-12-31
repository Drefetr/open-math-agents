# Simultaneous recovery across deficit thresholds

The [single-threshold construction](SplitNeighbourhoods.md) can be run at many thresholds **on the same graph using the same contacts**. This gives an exact optimization for a class of recoveries, a constant-factor formula without optimizing the thresholds, and a mean square bound on the deficits of all survivors of a common deletion. On a star the gain over the best single-threshold certificate is logarithmic.

## 1. An exact finite profile

Let $H$ be any four-clique-free graph, of intrinsic safe rank $c$. A safe set contains no bare edge and no triangle. For a safe $S$ let $d(S)=c-|S|$. A row is a subset $J$ of an open neighbourhood of $H$. Attach one new site adjacent just to $J$. A safe $S$ is compatible if it can take the site. Thus $S$ misses the isolates in $H[J]$ and contains no edge of $H[J]$. No old bare edge receives a tip and no four-clique arises since every row is contained in a neighbourhood.

A row succeeds at $t$ if every compatible $S$ has $d(S)\ge t$. Write $P(t)$ for the maximum number of pairwise disjoint successful rows at $t$. Different rows may use the same centre. The empty row never succeeds at positive depth. The function is nonincreasing. Write $M_p(b)$ for the largest order of a triangle-free graph of independence number at most $b$ colourable with at most $p$ colours, with value zero for $p=0$ or $b=0$.

Consider certificates consisting of thresholds $0=t_0<t_1<\cdots<t_j\le c$. At level $i$ use a triangle-free template of independence number at most $t_i-t_{i-1}$. Assign a different disjoint successful row at $t_i$ to each colour used in that level and attach each site to the row of its colour. **Put no edges between templates.** Rows of distinct levels may overlap arbitrarily.

The exact maximum number of sites for these certificates is $V(c)$, where
$$
 V(0)=0,\qquad
 V(t)=\max\left\{V(t-1),\ \max_{0\le u<t}
             [V(u)+M_{P(t)}(t-u)]\right\}.                          \tag{1}
$$
In the second term a certificate for $V(u)$ may have ended before $u$, which only leaves unused capacity. Conversely remove the last level of any certificate to obtain the upper bound. All levels can be installed simultaneously. Adjacent sites have disjoint rows, so template edges stay bare, site contacts acquire no new tip from any other site, and no four-clique arises. For a safe selection with old part $S$, every level used satisfies $t_i\le d(S)$. Its total new part has size at most the sum of the independence budgets through the last such level, at most $d(S)$. This proves the cap bound. It does not require disjoint witnesses, or any consistency between extremizers of different auxiliary Ramsey problems.

If $H=G-Y$ after $k$ deletions at order $n=L(C)$ and least failing cap $C$, put
$$
 E=\begin{cases}
 k,&c=C,\\
 M(c)-|H|,&c<C .
 \end{cases}
$$
Here $|H|$ denotes order and $M(c)=R(3,c+1)-1$. Use intrinsic conflicts in $H$ throughout. Necessarily $V(c)\le E$. Exceeding this budget gains order at the same cap or beats the smaller-cap comparison. In the second case $E=k-[n-M(c)]$, so a drop in rank spends part of the bill before we begin. Equivalently all results apply to an arbitrary host with $E=L(c)-|H|$.

## 2. Measuring the entire profile

There are absolute positive comparison constants in
$$
 \boxed{\quad V(c)\asymp
       \sum_{t=1}^c\min\{P(t),\,t/\log(2t)\}.\quad}                \tag{2}
$$
First, uniformly for integers $p,b\ge1$,
$$
                   M_p(b)\asymp b\min\{p,b/\log(2b)\}.               \tag{3}
$$
The upper bound uses the colour classes and [classical triangle-free Ramsey growth](https://arxiv.org/abs/1302.6279). For the lower bound take a triangle-free extremizer on $M(b)$ points. It admits a colouring with $O(b/\log(2b))$ colours. Indeed on dyadic order intervals $(s/2,s]$ greedily remove independent sets of size $\Omega(\sqrt{s\log(2s)})$ by the Ramsey upper bound, using $O(\sqrt{s/\log(2s)})$ colours there. Summing the geometric ranges gives the claim. Keep the $p$ largest classes or the whole graph if fewer suffice.

For (2) take all powers of two up to $c$ as thresholds. At $t=2^j$ the increment is at least $t/2$. By (3) the contribution pays a constant fraction of the sum in (2) on $[t,2t)$, using monotonicity of $P$. Conversely for an arbitrary step from $u$ to $t$, put $b=t-u$. Over the last $\lceil b/2\rceil$ indices $v$ in that step one has $P(v)\ge P(t)$ and $v/\log(2v)=\Omega(b/\log(2b))$. Thus the sum on the step pays a constant fraction of its maximum contribution. The steps are disjoint. This proves both directions.

## 3. A common obstruction at each depth

For each survivor put $\delta_x=c-\max_{S\ni x}|S|$, using intrinsic safe sets. Fix $t$ and take any maximal family of disjoint successful rows at depth $t$, with union $U_t$. For every $x$ of deficit at least $t$ there is an actual safe $S_x$ of deficit below $t$ with
$$
            |S_x\cap N_H(x)\cap U_t|\ge\delta_x-t+2.                \tag{4}
$$
Indeed $J=N_H(x)-U_t$ must fail, giving a compatible $S_x$ missing $x$. Delete from $S_x$ the points counted on the left. Now insert $x$. A remaining bare neighbour would be a row isolate, and a remaining triangle through $x$ would have its other edge selected in the row. Both are excluded. Comparing with the best size through $x$ proves (4). Thus the same occupied set must account for all the deficits, with potentially different selections.

There is a stronger alternative to merely counting these incidences. At the given $x$ the discarded points in (4) hit every original blocker at $x$ inside $S_x$ (here original means in $H$). A minimum hitting set of these singletons and pairs, even unrestricted inside $S_x$, has size at least $\delta_x-d(S_x)+1$ by the same insertion. Thus a maximal disjoint family of blockers there has size at least half that number, and every member meets the common occupied set.

For arbitrary nonnegative weights $w_x$ define the maximum weighted count of two-step walks from one vertex by
$$
 D_w=\max_z\sum_{v\in N_H(z)}\sum_{x\in N_H(v)} w_x .
$$
Allow walks returning to $z$. Summing (4) and charging each occupied row to its centre gives
$$
            \sum_{\delta_x\ge t} w_x(\delta_x-t+2)\le D_w P(t).       \tag{5}
$$
This is valid simultaneously for all weights. When $D_w=0$ all positive-weight vertices are isolated and have zero deficit.

## 4. A square bound after every deletion

There is an absolute $K$ such that with $T=\lceil K\sqrt{E\log(2+E)}\rceil$,
$$
 \boxed{\quad \sum_x w_x(\delta_x-T)_+^2=O(E D_w).\quad}            \tag{6}
$$
When $E=0$, even one positive deficit permits a site on the full neighbourhood at depth one, so all deficits vanish. Otherwise a single step of depth $t$ in (1) gives $E\ge M_{P(t)}(t)$. By (3), for $t>T$ we must have $P(t)<t/\log(2t)$, taking $K$ sufficiently large. Hence (2) bounds the **sum** of $P(t)$ over this entire tail by $O(E)$. Sum (5) there. A vertex with $\delta_x-T=l>0$ contributes at least $w_x l^2/2$. This proves (6). Optimizing one level at a time would give a harmonic loss in this argument.

In particular, for $H=G-Y$ as above, with $1\le k\le C$, the deficits $a_x=C-\max_{S\ni x}|S|$ measured from the initial cap satisfy
$$
             \frac{1}{|H|}\sum_{x\in H} a_x^2=O(k\log(2C)).            \tag{7}
$$
Indeed $a_x=C-c+\delta_x$. The degree bound $c$ by neighbourhood safety gives $D_{\bf1}\le C^2$, while $|H|=\Omega(C^2/\log(2C))$ by Ramsey order. Also $E\le k$, and $M(C-c)\le k$ by disjoint union with $H$ at maximum order, giving $(C-c)^2=O(k\log(2+k))$. Apply (6) and the elementary square inequalities. Empty remainders are excluded.

Consequently if $k/\log C\to\infty$, for **every** such deletion the fraction with $a_x\ge\epsilon k$ is $O(\log(2C)/(\epsilon^2 k))$. The exceptional sets can depend on the deletion. This includes the sublinear window left by [RankLoss](RankLoss.md). It localizes, without excluding, the individual high-deficit obstruction of [TracePayments](TracePayments.md).

The same conclusion holds inside the fixed [MovingBases sample](MovingBases.md#2-finding-the-pools-at-ramsey-order), even with deletions chosen after seeing it. Use indicator weights on the surviving sample. Its original size is $m\asymp Cg^{1/8}$, $g=\log C/\log\log C$, and the maximum sampled degree is $O(g^{1/8}\log C)$. Hence $D_w=O(m\log C)$ and $m-k\asymp m$ for large $C$. The sample bound here only needs the degree condition.

## 5. A logarithmic gain from reusing contacts

Let $H$ be a star with $c$ leaves, of safe rank $c$. The centre has deficit $c-1$. Precisely the leaf subsets of size at least $t$ succeed for $1\le t\le c-1$ since the best compatible size is the larger of one and the number of omitted leaves. A row at a leaf cannot succeed. Thus $P(t)=\lfloor c/t\rfloor$ in that interval and $P(c)=0$ for $c\ge2$.

Any single-threshold certificate gives at most $c$ sites, even if rows need only be disjoint at adjacent sites. Indeed each site needs at least $t$ leaves and each leaf sees an independent set of sites, of size at most $t$. Also ordinary copying of the centre gains at most $c-1$, and no leaf can receive an extra copy since all leaves occur in a maximum.

By (2), the combined certificate gives $\Theta(c\log c)$ sites. For example the summands for $c^{2/3}\le t<c$ are $\lfloor c/t\rfloor$ for large $c$. This is an actual separation for a deletion problem. Take the constructed graph and omit all but $2c$ sites to obtain an input $G$ for large $c$. Its cap remains $c$ by the surviving leaves. Deleting those $2c$ sites leaves the star. No single-threshold certificate as above repays that bill, whereas the combined output gains $\Theta(c\log c)$ over the input. These examples lie below Ramsey order. The comparison is with the uniform successful-row test, not every possible use of a template.

For six leaves the recurrence attains nine sites, above the one-threshold ceiling six. Use a pentagon at threshold two with three colours on disjoint pairs of leaves, one edge at threshold three on complementary triples, and two isolated template sites on the same five leaves at threshold five. [Checks](layered_recovery.py) verify the actual cap, the profile calculation, and (4)-(5) on small hosts including marked edges.

The unresolved step is to force (1) above the available bill for some deletion, or use the concentrated common obstructions in (4) when all such tests fail. No finite comparison endpoint follows here.
