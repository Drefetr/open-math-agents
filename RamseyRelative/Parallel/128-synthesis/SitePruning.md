# Ramsey recovery with different independent contacts at each site

The independent union in [NeighbourhoodCodes](NeighbourhoodCodes.md) can be dropped at **no loss in order of magnitude** up to maximum degree proportional to the neighbourhood sampling scale. The sites resolve conflicts separately. Section 2 applies even to representatives drawn directly from whole maximal safe selections. Section 3 gives a polynomial separation from every construction requiring a common independent pool on the same interface.

## 1. The construction

Let $H$ be four-clique-free with safe rank at most $c$. Safety excludes triangles and unsupported edges in $H$. Let $\mathcal A$ be an indexed family of $u$-sets with union $R$, each point occurring at most $D\ge1$ times. There are absolute positive constants $a,b,h$ and $r_0$ with the following property. For an integer $r$ suppose
$$
 r_0\le r\le a u/\log(2uD),\qquad \Delta(H[R])\le b r.
 \tag{1}
$$
For each safe $T$ with $d=c-|T|<u/2$ require
$$
                 |A-T|\le d+h u/r\qquad\text{for some }A\in\mathcal A.
 \tag{2}
$$
Then one can install $\Omega(ur)$ triangle-free sites with bare contacts into $R$, retaining $H$ at cap $c$. In particular taking the largest allowed $r$ recovers $\Omega(u^2/\log(2uD))$ sites. The independent examples of NeighbourhoodCodes §3 still give the matching universal upper bound in this regime.

Use the graphs $Q$ of [NeighbourhoodCodes §1](NeighbourhoodCodes.md#1-a-triangle-free-graph-with-expanding-small-sets), of order $\Theta(r^2\log r)$, maximum degree and independence at most $K r\log r$, with neighbourhood union fraction at least $\kappa j/r$ on any $j\le r$ sites. Take $\lfloor\delta u/(r\log r)\rfloor$ disjoint copies, where $\delta$ is small and $a$ sufficiently smaller that rounding loses at most half. The union $F$ has $f=\Theta(ur)$ sites and independence at most $K\delta u$.

Each $x\in R$ independently proposes the open neighbourhood of a uniform centre in each copy, independently between copies. A fixed site receives this proposal with probability at most $K_1/r$. The chance of proposing to at least one of any $j\le r$ sites is at least $1-\exp(-\kappa j/r)\ge\rho j/r$, by multiplying over copies.

Fix a total order of $R$. **At each site retain a proposal from $x$ exactly when no earlier neighbour of $x$ proposed there**, regardless of whether that earlier proposal survived. Thus every site's contacts are independent. Each point's final sites are also independent since they are contained in its proposals. No new triangle occurs, all new edges are bare and old supports are unchanged.

### Controlling losses simultaneously

Fix $A$ and one site $v$. Write $B=\max(1,\Delta(H[R]))$ and let $b_x$ count the later neighbours of $x$ in $A$. The number of points of $A$ blocked at $v$ by earlier proposals is at most
$$
 Z_v=\sum_{x\in R} b_x{\bf1}_{x\text{ proposes to }v}.
$$
Here $b_x\le B$, $\sum b_x\le u B$. Independence across points and convexity on $[0,1]$ give
$$
 \mathbb E\exp(Z_v/B)\le \exp((e-1)K_1 u/r).
$$
Choose $b$ small enough and $r_0\ge1/b$. Then $\Pr(Z_v>u/4)\le\exp(-u/(8B))$. Charge this event **once per site** for $A$.

For any $j$-set $J$ of sites with $1\le j\le r$, if none of those events occurs then at most $uj/4$ pairs in $A\times J$ are blocked. At least half the points have at least half of $J$ available. Expose proposals in the fixed order. Whether a point qualifies and its available sites are known before revealing its own proposals. At each qualifying point the conditional probability of hitting the available part is at least $\rho j/(2r)$.

Use the first $\lfloor u/2\rfloor$ qualifying trials, padding with fresh Bernoulli trials of that lower parameter if necessary. Their successes dominate a binomial with those parameters, by coupling each trial using a fresh uniform variable conditional on the past. Thus for some absolute $\lambda>0$ the chance of fewer than $\lambda uj/r$ distinct retained points hitting $J$ **and** no site overload is at most $\exp(-\lambda uj/r)$. Padding is unused on that joint event. We never condition the sampling law on absence of overload.

The probability of failure for one $A$ is therefore at most
$$
 f e^{-u/(8B)}+\sum_{j=1}^r f^j e^{-\lambda uj/r}.
$$
The event reads proposals only on $A$ and its earlier neighbours. At most $u(B+1)$ variables are read, each used in at most $(B+1)D$ events. Since $f=O(u^2)$, $B\le u$ and $u/r\ge\log(2uD)/a$, choosing $a$ sufficiently small puts the bound below $1/[e(1+u(B+1)^2D)]$. The symmetric local lemma as in NeighbourhoodCodes §2 gives simultaneous success.

Take $K\delta<\min(1/2,\lambda/4)$ and $h<\lambda/4$, with $a$ small enough also to have $\lambda u/(2r)\ge1$. Every independent $j$-set of sites with $1\le j\le r$ hits at least $j+hu/r$ points of every $A$. For larger independent sets just $r$ sites hit at least $\lambda u$, enough for the same bound. All hits must be absent from a compatible $T$, so (2) pays $j\le d$. Deficits at least $u/2$ already cover the independence of $F$. This proves the construction.

## 2. A simultaneous obstruction without any initial row

At the least failing cap $C$, take maximum order $N=L(C)>M(C)$ then minimum marks. As in [NeighbourhoodCodes §5](NeighbourhoodCodes.md#5-a-first-failure-consequence), use any four-clique-free $H$ of order $N-p$ with fewer marks and cap $c\le C$. The allowance for additional bare sites is
$$
 E=\begin{cases}p-1&c=C,\\ M(c)-N+p&c<C.\end{cases}
$$
It increases by at most the number of vertices deleted. This follows from mark minimality at equal order and smaller-cap comparison otherwise.

Take $u$ growing, $u\le P$, $E\le P=o(u^2/\log u)$, with integer $P$. Fix a region meeting every inclusion-maximal safe selection of deficit below $u/2$ in at least $u$ points. Take the traces of those selections there. The region may be **all of $H$** when $c\ge 3u/2$. Pack traces maximally at pairwise symmetric difference greater than $z=\lfloor\theta u^2/P\rfloor$. Choose any $u$ representatives per packed trace, indexed by that trace. Write $R$ for their union. There are fixed constants $K_2$ large and $\theta,\theta'$ small such that with
$$
 r=\lceil K_2 P/u\rceil,\qquad q=\lfloor br\rfloor,\qquad
 D=\lceil\exp(\theta' u^2/P)\rceil
$$
the following holds after **every** deletion $Y$ of at most $P$ vertices.

* Either $H[R-Y]$ has a set of more than $Pq/2$ distinct edges of maximum degree at most $q$,
* or there is an additional set $Z\subseteq R-Y$ of at most $P$ points leaving maximum degree at most $q$ there, and a nonempty subfamily of the original representatives each having more than $u/2$ points outside $Y\cup Z$ occurring in more than $D$ members of this very subfamily.

In the first case the packing has a matching of size greater than $P/4$ by greedy extraction. In the second the subfamily has more than $D$ members. Both conclusions concern one original graph and the same representatives.

**Proof.** Take a maximal edge set under degree bound $q$. If the first outcome fails, its saturated points number at most $P$. Use them for $Z$. Every remaining edge was taken, proving the degree bound. Discard representative sets with fewer than $\lceil 3u/4\rceil$ survivors. Put $u'=\lfloor u/4\rfloor$. While possible remove a set with $u'$ surviving points of current frequency at most $D$ and reserve those points for it. If anything remains, each remaining set has the claimed recurrent points. Otherwise the reserved sets have frequency at most $D$ by counting from each point's first use.

Use $H-Y-Z$ at the old cap parameter. Every intrinsically safe $S$ there with deficit $d<u'/2$ was safe in $H$ and extends to an original maximal selection by adding at most $d$ points. Thus some original representative set has at most $d+z$ points outside $S$. It survived the discard since $z\le u/8$, and its reserved points satisfy (2) at $u'$ since $z\le hu'/r$. The allowance is now at most $3P$. Choose $K_2$ large enough for §1 to give more than $3P$ sites and $q\ge1$, then $\theta'$ small enough for (1) since $\log(2u'D)=(\theta'+o(1))u^2/P$, finally $\theta$ small enough for the two bounds on $z$. This contradicts the allowance.

In particular with fewer than $D$ packed traces, even arbitrary choice of representatives and a common deletion leave $\Omega(P^2/u)$ actual edges with the stated degree control. This does not exclude dense contact graphs or prove the universal comparison.

## 3. Separation on an actual host

Take a triangle-free graph $B$ on $m$ vertices and $u$ disjoint copies as labels. For each position $i$ of $B$, the corresponding column $A_i$ contains one label per copy. We enforce these disjoint options by the [switch construction](SurplusGroups.md#4-a-sharp-host-with-actual-witnesses) with $l=mu$ levels and $m$ options per level. Each option vertex sees all labels outside its column in the auxiliary construction. **Replace each such option-label edge by its own path of length three.** This is necessary because labels now have edges. The resulting graph is triangle-free.

Let $s$ be the number of replaced edges. Fix a selection of original vertices respecting all unsubdivided edges. Then each path contributes at most one internal point, zero if both endpoints are selected. These bounds are attained simultaneously. Equivalently one can delete a selected option endpoint for each violated original contact, paying at most the number of lost internal points, without changing the selected labels. Thus the maximum size at fixed independent label set equals $s$ plus the auxiliary independence optimum with those same labels.

Each level contributes at most $m$ and exactly $m-1$ optimally when no option is available, by the binary tree count in SurplusGroups. Since there are at most $l$ labels, cap is $c=s+lm+u$. Each column occurs in a maximum. Any selection of deficit $d<u$ has labels contained in some column and at least $u-d$ of them. Hence (2) holds with zero extra error and $D=1$.

Choose $B$ from NeighbourhoodCodes §1 at parameter $\lfloor\sqrt u\rfloor$. Then $\Delta(B)=O(\sqrt u\log u)$ and $\alpha(B)/m=O(1/\sqrt u)$. Section 1 installs $\Omega(u^2/\log u)$ sites using the labels. Conversely any **single independent pool** of labels has at most $u\alpha(B)$ points and meets some column in $O(\sqrt u)$ points. Drop those points from its maximum. Any independent site selection with contacts restricted to that pool can now accompany the remainder, hence has size $O(\sqrt u)$. A triangle-free site graph of this independence has order $O(u)$ even by the elementary degree and greedy bounds. The separation compares bare extensions on exactly these labels below extremal order.

[Checks](site_pruning.py) exercise pruning, the switch and path calculation, and both stages of the obstruction.
