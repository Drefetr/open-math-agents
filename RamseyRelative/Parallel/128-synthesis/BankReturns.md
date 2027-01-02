# What the exterior can return against the bank

The singleton placement in [BankTrimming](BankTrimming.md) has a limitation independent of how the matching is rounded. At the scale of [ReservedTips](ReservedTips.md), **every** such placement admits an oversized selection if the order payment is strict. We can prescribe the sites in that selection. The same argument in the original graph packs disjoint blockers for almost every member of any large independent pool.

## 1. A return with prescribed sites

Write $M(k)$ for the largest triangle-free order at independence at most $k$, including $M(0)=0$. Assume the comparison at ranks below $C$. Thus any four-clique-free graph of order greater than $M(k)$, $0\le k<C$, contains an intrinsically safe set of size $k+1$. Safety excludes triangles and edges with no common neighbour.

Use an unchanged induced exterior $B$ and sites $U$ with $m=|U|$. In the graph under test prescribe any **independent** $I\subseteq U$ of size $1\le t\le c\le C$. The following records live entirely on $B$, with a label $u\in I$.

* Record $\{x\}$ for a bare edge $ux$ in the graph under test.
* For each triangle $uxy$ with $x,y\in B$, record $\{x,y,z\}$ for **each** common neighbour $z$ of $x,y$ in $B$.

After any $X\subseteq B$, keep precisely the records disjoint from $X$. If none remain, every intrinsically safe selection in $B-X$ can accompany $I$. Indeed the exterior stays safe on restoring vertices. A selected pair $x,y$ completing a triangle at $u$ would need some surviving exterior tip to be selectable in the first place. Independence rules out all conflicts using two sites. Conversely any surviving record gives a counterexample to universal accompaniment, using just the singleton or the pair. This converse concerns selections of unrestricted size.

Consequently if the records have a transversal $X$ with
$$
                |X|< L_t:=|B|-M(c-t),                              \tag{1}
$$
there is a safe $(c+1)$-set **containing $I$**. Only the comparison on the original exterior was used. In particular this gives a direct deletion certificate if a proposed cap proof rules out such an extension of just this $I$. It requires no cap proof on selections using other sites.

A tip can be much cheaper than the endpoints. Take disjoint edges $x_i y_i$ and join both ends of every edge to $u$ and $z$, with $uz$ absent. With site $u$ the transversal $\{z\}$ suffices at arbitrary width. Counting the disjoint pairs alone gives an unbounded overestimate.

## 2. The singleton test is dominated

At order $n>M(C)$ pay $P$ vertices in total, counting omitted sites, and let $|B|=n-P-m$. Target $c=C-j$ with $1\le j\le C$ and surplus $e=n-P-M(c)>0$. Put a triangle-free template $Q$ on the sites and write $s=\alpha(Q)$. If $s>c$ the sites alone win. Otherwise take **any** maximum independent set in the template, with $s>0$. Then
$$
 L_s=e+M(s)-m+\big[M(c)-M(s)-M(c-s)\big].                       \tag{2}
$$
Here $m\le M(s)$. For $s\le c/2$ and $c-s\ge3$ the bracket is at least $s+1$ by the [ordinary merge](../111-synthesis/Bridge.md). Thus even a joint cover costing $s+1+M(s)-m$ forces an extension. Singleton rows cost at most $s$ regardless of overlap, placement or origin. The same applies to a row consisting of just the two ends of one edge, at cost one. In general the necessary cost to stop this prescribed extension is at least (2), including the entire gap between template order and Ramsey order.

**Uniform sublinear payment.** Suppose $P+m=o(n)$ along least failures with $C$ growing. For singleton rows the conclusion holds for every strictly funded target, including those outside the merge range. Indeed failure to extend the prescribed set would give
$$
              n\le M(c-s)+P+m+s .
$$
Here $n=\Theta(C^2/\log C)$ by [Ramsey growth](RankLoss.md) and deleting a closed neighbourhood of size at most $C+1$ to return its centre. By disjoint union $M(j+s)\le M(C)-M(c-s)<P+m+s=o(n)$, whence $j+s=o(C)$. This puts us back in the merge range. For $m=0$ apply smaller-cap comparison directly. This rules out the singleton strategy on the repeated bank even allowing arbitrary new singleton contacts. The cycle controls in BankTrimming have no such order hypothesis.

## 3. Simultaneous packing in the original graph

Now take $c=C$ and **any** prescribed independent $U$ of size $m$ in the original least failure, $B=V(G)-U$. Choose $1\le t\le m$, preliminary deletion $Y\subseteq B$ and positive integer quotas $r_u$. If
$$
 |Y|+3\sum_{u\in U}r_u < n-m-M(C-t),                             \tag{3}
$$
all but at most $t-1$ sites can simultaneously receive their entire quotas in records outside $Y$, with all records pairwise disjoint on the exterior, including their tips.

Greedily take a surviving record of any unfilled site and remove its exterior points until stuck. If $t$ sites are unfilled, the removed points together with $Y$ satisfy (1) for these sites. This contradicts the original cap. One may replace the factor-three bill by the actual union size at a stall. The procedure also works on a rewired bank if every independent $t$-set is known to resist extension. In that case the unfilled sites induce independence below $t$ in $Q$.

For any fixed $0<\delta<1$, take $t=\lceil\delta m\rceil$ as $m$ grows. The right side of (3) exceeds $M(t)-m$ by disjoint union. Hence for some constant $a_\delta>0$ one can allow
$$
 |Y|\le a_\delta m^2/\log m,\qquad
 r_u=\lfloor a_\delta m/\log m\rfloor .
$$
This gives $\Omega_\delta(m^2/\log m)$ physically disjoint records. At $m=\Theta(C)$ this is a positive fraction of the whole order. Such a pool exists in any fixed positive-density region by taking the larger shore of a bipartite selection from [LinearFrequencies](LinearFrequencies.md), conditional on its Davies et al. input. The finite packing and its conclusion for a given pool need no such input.

### A simultaneous frequency consequence

There is even a single distribution on these packings with a lower bound for every vertex outside a small exceptional set. Fix $\eta>0$ small and take a diffuse bipartite selection of size $h=\Theta(C)$ in the whole graph with each marginal $h/n$. Choose a shore by a fair coin. For a fixed preliminary deletion $Y$ of size at most $a C^2/\log C$, discard its vertices from the shore. Use the remaining shore as $U$. With $t=\lceil\eta h\rceil$, use uniform quota $\lfloor a C/\log C\rfloor$ for sufficiently small $a=a(\eta)>0$. Inequality (3) holds uniformly when $m\ge t$, since $m\le h$ and $M(t)=\Omega_\eta(C^2/\log C)$. For $m<t$ just leave the shore unfilled.

Every vertex outside $Y$ starts with probability $h/(2n)$ and the total lost probability there is below $t$. Thus fewer than $4nt/h$ vertices outside $Y$ have probability below $h/(4n)$ of receiving a full quota. The exceptional set depends on the law. This statement uses the same external input as LinearFrequencies. It does not allow the exceptional set to be prescribed.

**Limit.** The records have actual supporting tips, but their endpoints need not coexist in a single large safe selection. [ReservedTips](ReservedTips.md) provides that different guarantee within each of its rounds. The present packing does not by itself pay for a wider-row construction or settle the comparison.
