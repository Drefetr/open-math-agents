# One law on actual excesses for deletion and sparse regions

[RegionGame](RegionGame.md) gave a law on the input list. We can require **the same law to come from actual failures of installed graphs**, while controlling the occurrence of every point surviving in the response. This uses the direct cap bound on the sites and the sparse contact argument in the same experiment. The entropy cost is that of the selected list index, even if many exterior selections and site sets realize it.

## 1. Statement

Use a four-clique-free host $H$ at safe cap $c$. Safety excludes triangles and bare edges in the graph being tested. On $R\subseteq V(H)$ use a nonempty indexed family $\mathcal A$ of $u$-sets, $L=\log(2u|\mathcal A|)=o(u)$, $0\le h\le L$ integral. Suppose every intrinsically safe $T$ of deficit $d=c-|T|<u/2$ satisfies
$$
                     |A-T|\le d+h\quad\text{for some } A\in\mathcal A.       \tag{1}
$$
Use fixed $0<\rho<1$ and $0<\sigma<\min(\rho/4,1/4)$. For suitable small constants $\eta,\beta>0$, take
$$
       m=\lfloor\eta u^2/L\rfloor,\qquad s=\lfloor\sigma u\rfloor,\qquad
       r=u-s+1-h.
$$
An allowed region $X\subseteq R$ has induced maximum degree at most $\beta u/L$. Choose $1\le k<|R|$. Suppose no deletion of $k$ points of $R$ permits installing $m$ triangle-free sites with only bare contacts into the surviving part of $R$ at cap $c$.

In particular take the maximum order $N=L(C)>M(C)$ at a least failing cap $C$ and minimize marks there. The hypothesis holds on this graph at $c=C$ for **every $k<m$** in range. On a host of order $N-p_0$ with fewer marks it holds if $m-k>p_0-1$ at $c=C$, or if $m-k>M(c)-N+p_0$ at $c<C$, by the same order comparison. Here $L(C)$ denotes extremal order, separate from the logarithm $L$.

For large $u$ there is one experiment with a physical $k$-deletion $Y$, a fixed site template of independence at most $s$, one installed wiring for each outcome, and a safe excess $T\cup J$ in that wiring with $J$ the site part. Choose $A$ by (1) and any $r$-set $Q\subseteq A\cap T$ by a prescribed rule. Put
$$
    \pi_A=\Pr(\text{chosen index is }A),\quad
    p_z=\Pr(z\in Q),\quad p=\max_z p_z,\quad
    e_*=\min_{X\ \mathrm{allowed}}\Pr(|X\cap Q|<\rho u),\quad
    H_\pi=\sum_{\pi_A>0}\pi_A\log(1/\pi_A).
$$
Then $Y$ is supported on points of maximum marginal $p$, and for **every** $\theta>0$,
$$
 \boxed{\ (1-e^{-\theta})kp
     \le H_\pi+\theta(h-1)+
       \min\!\left\{\theta s,\ m\log(1+(e^\theta-1)e_*)\right\}. \ }          \tag{2}
$$
In particular $p\ge r/|R|$ and
$$
                kp\le s+O(\sqrt{sL}+L) .                                 \tag{3}
$$
This follows by taking $\theta=\sqrt{L/s}$. The full bound also limits simultaneous concentration in every part of the graph. For a sublist $\mathcal B$ with union $W$ one always has $r\pi(\mathcal B)\le p|W|$. The second term in (2) requires **every** allowed region to miss actual survivors at rate at least
$$
       \frac{\exp(((1-e^{-\theta})kp-H_\pi-\theta(h-1))/m)-1}{e^\theta-1}.
$$
For example if $L=o(ku/|R|)$ one may let $\theta\to0$ slowly and obtain
$$
                    e_*\ge (1-o(1))kp/m .                                \tag{4}
$$
The same law works throughout. The choice rule for $Q$ may be arbitrary but must be fixed before taking the law.

## 2. Ensuring a reply for every pure experiment

Fix a $k$-set $Y$ and an ordered tuple $X_1,\ldots,X_m$ of allowed regions, repetitions permitted. Use the assignment in [RegionGame §2](RegionGame.md#2-turning-the-regions-into-bare-contacts), choosing its template constant $\delta$ small enough to give independence at most $s$. That proof after fixing the regions and deletion needs only that a tested trace with $D_A=|Y\cap A|<\rho u/2$ has at least $\rho u/2$ surviving eligible points per good site. A site is good for $A$ when $|A\cap X_v|\ge\rho u$. No preliminary inequality relating $D_A$ to misses is used in the assignment.

In fact any nonempty independent set of $j$ good sites hits at least $j+h$ distinct surviving points of $A$. For $j\le r_0=\lfloor\epsilon u/L\rfloor$ the sampling bound there is $\lambda uj/r_0$, at least $j+L$ for small enough $\epsilon$. For larger $j$ use $\lambda u$ hits and take the template independence below $\lambda u/2$ as well. These choices are made uniformly before any experiment. Fix one successful assignment per tuple.

By hypothesis there is a safe excess with exterior $T$ and $j=|J|>d$. The exterior was safe in $H$ because deletion cannot create new support and no new contact makes a triangle. Take $A$ from (1). Since $d\le s-1$, we have $D_A\le d+h<\rho u/2$ and $|A\cap T|\ge r$. Let
$$
              B_A=\#\{v:|A\cap X_v|<\rho u\}.
$$
At most $d+h-D_A$ surviving points of $A$ are missing from $T$. Consequently
$$
             D_A\le s-1+h,\qquad D_A\le B_A-1+h,\qquad B_A\ge1.             \tag{5}
$$
Indeed each good site selected costs one distinct omission, and if all selected sites were good the extra $h$ hits would preclude excess. Fix one such reply, including $Q$, for each tuple.

## 3. Coupling the two optimizations

Start with a trial law on the finite replies. Compute its point marginals $p_z$ and costs $e_X=\Pr(|Q\cap X|<\rho u)$. At temperature parameter $a>0$ draw a $k$-set $Y$ with probabilities proportional to $\exp(a\sum_{z\in Y}p_z)$ and, independently, $m$ independent regions with probabilities proportional to $\exp(-a e_X)$. Return the fixed reply. The induced map on the probability simplex is continuous, so Brouwer gives a fixed point. Along a subsequence as $a\to\infty$ take a limit of the laws, including all inputs and replies. The site regions remain independent with one common law $\nu$, independent of $Y$. By the ratio formula every supported region minimizes $e_X$ and every supported deletion maximizes the sum of its point marginals.

Write $x_z=\Pr(z\in Y)$. Since $Q$ avoids $Y$, $x_z+p_z\le1$. There must be more than $k$ points at the positive maximum $p$, for otherwise each of them is always deleted. Thus $Y$ only uses these points and
$$
                \mathbb E x(A)\ge\mathbb E x(Q)=kp .                      \tag{6}
$$
Here $x(S)=\sum_{z\in S}x_z$ uses **marginal** prices. It is not the actual intersection with the coupled deletion. For each fixed list index set $q_A=\Pr_{X\sim\nu}(|A\cap X|<\rho u)$. Since $Q\subseteq A$,
$$
                 \sum_A\pi_A q_A\le e_* .                                 \tag{7}
$$
An independent region from the optimal law is used to evaluate (7).

For a fixed index $A$, the product-weight deletion has $\mathbb E e^{-\theta D_A}\le \exp(-(1-e^{-\theta})x(A))$ by [SurvivorLaw §2](SurvivorLaw.md). Indeed exclusion events are negatively correlated also after further exclusions, by log concavity of the elementary symmetric sums of the remaining weights. Expanding the exponential as a product of nonnegative affine functions of the exclusion indicators proves the bound, which passes to the limit. For this fixed $A$, $B_A$ is binomial with parameters $m,q_A$ and independent of $D_A$.

Apply (5) as a necessary event for returning that index, **without conditioning** the input distribution on the reply. Markov's inequality for $e^{-\theta D_A}$ and $e^{\theta(B_A-D_A)}$ gives, for every active index,
$$
 (1-e^{-\theta})x(A)\le \log(1/\pi_A)+\theta(h-1)
           +\min\{\theta s,m\log(1+(e^\theta-1)q_A)\}.
$$
Average the two bounds separately, apply (6), (7) and concavity of the logarithm. This proves (2). In particular the entropy term does not count choices of $Q$, ordered tuples, or excesses within an index.

## 4. Testing diffuse laws only

In the regime $L=o(ku/|R|)$, to prove installation it suffices to beat (4) by a fixed factor for every law on pairs $(A,Q)$, $Q\subseteq A$, $|Q|=r$, having $p\le (s+O(\sqrt{sL}+L))/k$ as in (3). One may further restrict to $Q$ actually possible under the fixed selection rule. On the original extremal graph with $u=\Omega(C)$, polynomial list size and $k=\lfloor m/2\rfloor$, the regime is automatic. Neighbourhoods are safe, so maximum degree is at most $C$ and greedy independence gives $|R|\le C(C+1)$. Here $p=O(\log u/u)$, yet every allowed region misses at least $(1/2-o(1))p$ of the same replies.

For example, suppose for each such law one can find a distribution on allowed regions (possibly depending on the law) and sublists $\mathcal B_i$ of unions $W_i$ such that the miss probability on each pair is at most
$$
                   \epsilon_0+\sum_{i:A\in\mathcal B_i} a_i
$$
for nonnegative $a_i$. Then $e_*\le\epsilon_0+p\sum_i a_i|W_i|/r$. Thus under failure one must have
$$
             \epsilon_0 |R|/r+\sum_i a_i|W_i|/r\ge(1-o(1))k/m.              \tag{8}
$$
This comparison allows overlap. Charging the full mass of a separately optimized law to every difficult sublist can give a much larger bill.

### A control on one common list

Use $\rho=1/200$, $\sigma=1/2000$, $h=0$, $k=\lfloor m/2\rfloor$. Take one block of six coordinates and $u$ other blocks of $q=\lceil5\log_2 u\rceil$ coordinates. Each coordinate is a balanced complete bipartite graph, with shore sizes summing to $u$ per block when one shore per coordinate is counted. Balance the sizes as equally as possible. There are no other label edges. Take the options of all whole-shore choices in one block. The [path switch host](OppositeShoreCodes.md#3-necessity-and-comparison-on-one-host) works unchanged with unequal numbers of options per block. Each option occurs in a maximum and (1) holds with these options. Here $|R|=2u(u+1)$, $L=\Theta(\log u)$ and the regime of (4) holds.

On the **full input list**, the sufficient inequality of RegionGame fails for the law uniform on the six-coordinate block alone. Indeed in each coordinate an allowed region has at most $\beta u/L$ points on at least one shore. Some option therefore has fewer than $\rho u$ points in the region. Its miss rate is at least $1/64$, while $b_k\le u=o(m)$. In contrast a law uniform on the other blocks and options and on $r$-subsets of each option has peak marginal $r/(2u^2)$, consistent with the cap bound (3) alone.

For a common law use the random independent region picking one fair shore at each coordinate in every block. One agreement in the short block covers more than $\rho u$ points even after losing $u-r$ arbitrary points, so its miss probability is at most $1/64$. In a long block a miss requires fewer than $0.02q$ agreements since each contributes at least $u/(2q)$ before losses. This probability is at most
$$
                  [e^{0.08}(1+e^{-4})/2]^q\le u^{-3}
$$
by the exponential moment at $-4$. Thus the left side in (8) is at most $u^{-3}|R|/r+2u/(64r)<1/10$, a contradiction. We obtain $\Omega(u^2/\log u)$ net sites. This separates the two tests on the given list. It does not exclude preprocessing, for example deleting the entire short block before applying the older method. As in the path switch example, a single bare site with no label deletion is impossible, and pure label deletion followed by disjoint Ramsey recovery pays no surplus. The control is below extremal order.

This leaves open whether the coupled reply law is possible for every affordable opening at a least failure. [Checks](excess_law.py) exercise a finite joint reply law, the exponential estimates and the mixed list.
