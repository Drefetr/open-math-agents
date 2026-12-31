# Paying for small selections and recovering at Ramsey scale

The one-site exception in [PairedSites](PairedSites.md) can be removed throughout the upper part of the [individual deficit window](RankLoss.md). The payment covers a growing interval of site counts. This permits a template whose degree also grows. All payments below delete actual vertices from the output.

## 1. Result

Let $H$ be four-clique-free of safe rank at most $c$, where safe selections avoid triangles and bare edges. Fix $x$ and put
$$
 N=N_H(x),\quad n=|N|,\quad L=H[N],\quad O=V(H)-(N\cup\{x\}),\qquad
 d=c-\max_{S\ni x}|S|
$$
using safe sets. Write $K$ for the number of distinct $T\cap O$ over **inclusion-maximal** safe $T$ of size greater than $c-d/4$. Assume $\Delta(L)\le D$ for a fixed constant. All logarithms are natural.

There are constants $\kappa,\epsilon>0$ depending only on $D$. For any sufficiently large integer $a$ with
$$
 a\log d\le\kappa d,\qquad a\log a\log d\le\kappa d^3/n,
 \qquad m_0=da/\log a,\qquad J=\min(d,m_0d/n),
 \tag{1}
$$
if $J$ is sufficiently large, then
$$
 \boxed{\quad K\ge\exp(\epsilon J)\quad\text{or one can gain at least }
                   \epsilon m_0\text{ vertices at cap }c.\quad}       \tag{2}
$$
In fact the first outcome gives that many exteriors with **pairwise symmetric difference greater than $\epsilon J$ between their availability sets** $A_U$ defined below. It is enough to price a cover in the link even when exponentially many different exterior sets activate its edges.

The gain is net of the payment. No pivot, condition on exterior contacts, or small blocking row for a maximum is needed.

For $H=G-Y$ at [maximum order](DistanceRecovery.md) in a least failure use $c=C$ and bill $E=|Y|$, or $c=s(H)<C$ and $E=M(c)-|H|$. Whenever $E<\epsilon m_0$ the pattern bound holds. In particular:

* If $n=O(d^2/\log d)$, choose $a=\lfloor\lambda d/\log d\rfloor$ for sufficiently small fixed $\lambda>0$. The gain scale is $\Theta(d^2/\log d)$ and the forced log count is $\Omega(d)$. This includes $c=C$, $d=\Omega(\sqrt{C\log C})$, $|Y|=O(d)$ since $n\le C$ by neighbourhood safety. At this scale the conclusion holds even for bills little-oh of $d^2/\log d$.
* For $n\ge d^2/\log d$ take $a=\lfloor\lambda d^3/(n\log^2 d)\rfloor$ when $d^5/(n^2\log^3 d)\to\infty$. Then $a$ is at least of order $\sqrt{d/\log d}$, and (1) holds for small $\lambda$. At linear bills the forced log count is $\Omega(d^5/(n^2\log^3 d))$. Thus there is also a growing bound below the upper window, for example whenever $d\gg C^{2/5}\log^{3/5} C$ and $n\le C$ in this range.

The link degree assumption concerns the original remainder. Sparse edges of a residual subgraph alone do not imply it.

## 2. One supply of stars

For each counted exterior $U$ take $A_U=\{v\in N:U+v\text{ safe}\}$. Its conditional graph $F_U$ has the edges of $L[A_U]$ with a tip in $U$. Every independent subset of $F_U$ can accompany $U$, since $N$ itself is safe. Also $|A_U|>3d/4$ since $U+x$ is safe and $T$ misses $x$.

Choose centres at mutual link distance at least four with at least $\sigma d$ centres in each $A_U$, for a fixed $\sigma>0$ depending only on $D$. This works whenever $\log K$ is sufficiently small compared to $d$. Give each vertex a fair bit and retain the ones with all other bits zero within distance three. In each $A_U$ greedily test at least $3d/(4(1+D)^6)$ points at distance at least seven. Their trials are independent with probability at least $2^{-(1+D)^3}$. The binomial lower tail and a union bound give the claim.

At each centre $v$ the two sides are $\{v\}$ and $N_L(v)$. Both are independent by four-clique exclusion, and distinct closed stars are disjoint and anticomplete. A site can take either side or neither, independently across stars. Its row is independent, so all its contacts are bare provided adjacent sites have disjoint rows. This also preserves all old bare edges.

Suppose an old safe part $S$ extends in $H$ to a counted $T$ of exterior $U$. If $S$ misses entire closed stars at $h$ distinct centres in $A_U$, then
$$
                              |S|+h\le c.                              \tag{3}
$$
Indeed $S\cap N$ is independent in $F_U$ since it lies inside $T$. Add those centres there and use the whole of $U$. This comparison is in $H$, even for centres subsequently deleted.

## 3. A growing template and one common payment

Use disjoint copies of a triangle-free extremizer of independence number $a$ and order $M(a)=\Theta(a^2/\log a)$ by [Ramsey growth](https://arxiv.org/abs/1302.6279). Its maximum degree is at most $a$. Take $\lfloor\beta d/a\rfloor$ copies for a small constant $\beta>0$ chosen below. Thus $Q$ has order $m=\Theta_\beta(m_0)$ and independence number at most $\beta d<d/4$.

From the common supply of centres sample uniformly without replacement up to $\lfloor m/(4(D+1))\rfloor$ centres, taking all if fewer exist. Delete their entire closed stars at the end, costing at most $m/4$. For every $U$ the expected number of paid available centres is at least $c_0 J$ for a constant $c_0>0$, since the supply has size at most $n$. By the hypergeometric lower tail there is one payment giving every $U$ at least $j=\lfloor c_0J/2\rfloor$ such centres if $\log K<\epsilon J$ with sufficiently small $\epsilon$. By (3) all site selections of size at most $j$ are covered. We can still use **all** centres in the next argument. We never add the two counts.

## 4. Larger independent selections

At each centre independently, mark sites independently with probability $1/(16a)$. Retain a mark only when no neighbour is marked. Each retained site independently takes a random side. Adjacent sites therefore have disjoint rows. The resulting graph before payment is four-clique-free, with all template edges and site contacts bare. After induced deletion every safe selection was safe before deletion.

Fix an independent set of $i\ge2$ sites. A centre succeeds if both sides are requested, which excludes its whole star. For some absolute $b>0$ the success probability is at least
$$
 b\min(1,i^2/a^2),
 \qquad\text{and failure probability is at most }\exp(-b i/a)
                       \quad(i\ge a).                                \tag{4}
$$
Expose marks outside the set. The number disabled inside is bounded by the sum of outside mark indicators weighted by their numbers of neighbours inside. The weights are at most $a$, sum at most $ia$, and expected weighted sum at most $i/16$. With probability at least $3/4$ fewer than $i/4$ are disabled. The remaining sites split into two groups each of size at least $i/4$ (round up, also for $i=2,3$). Request a specified side in each group, using opposite sides. The independent trials give the first bound. For the second, the probability the weighted sum reaches $i/4$ is at most
$\exp(((e-1)/16-1/4)i/a)$ by the exponential moment at $1/a$ and convexity on $[0,1]$. Otherwise missing a side has probability at most $2\exp(-3i/(128a))$. Absorb prefactors for large $i/a$ and use the first bound on the remaining compact interval.

For each exterior use $\lceil\sigma d\rceil$ available centres. For $j<i\le a$ the mean success count is at least $b\sigma d i^2/a^2$. By (1),
$$
 dJ/a^2=\min(d^2/a^2,d^3/(na\log a))\ge (\log d)/\kappa
$$
for large $d$ and small $\kappa$. Choose $\beta$ first, then $\kappa$ sufficiently small. Thus the mean exceeds $100 i\log d$, and the probability of fewer than $i$ successes is at most $\exp(-10i\log d)$.

For $i\ge a$ and $i>j$ choose $\beta<\min(1/4,b\sigma/4,\sigma/4)$. The probability of fewer than $i$ successes is at most $\exp(-\Omega(d i/a))$. Indeed for bounded $i/a$ use the first bound in (4) and the binomial lower tail. For large $i/a$ at least half the centres must fail, so use the second bound and sum over at most $2^{\lceil\sigma d\rceil}$ subsets. Decrease $\kappa$ so this also gives $\exp(-10i\log d)$. These choices are noncircular since the constants in (4) are absolute and $c_0$ can be fixed after $\beta$ independently of $\kappa$.

Now $m\le d^2$ for large $d$ and $\log K<\epsilon J=O(j)$. Summing over all $K$ patterns and at most $m^i$ site sets at each size proves simultaneous success. Any excess would use independent sites and an old part of deficit below $d/4$, extendible to a counted $T$. Apply (3) using the payment or the successes according to size. This proves (2) after decreasing $\epsilon$ for the net gain.

## 5. Separation on the link

Run the proof on a maximal list of exteriors whose $A_U$ are pairwise separated by more than $\epsilon J$ in symmetric difference. Replace $K$ in the union bounds by the list size. If the list is short, each actual pattern loses at most $\epsilon J$ available centres relative to its representative. Use the payment up to $\lfloor j/2\rfloor$ sites and require **twice** the site count in successes for larger sets. The small-size mean estimate still holds by decreasing $\kappa$ to account for the halved cutoff. The large-size estimates hold with the same $\beta$ since $2\beta<b\sigma/2$ and $2\beta<\sigma/2$. Take $\epsilon$ small enough that $\epsilon J\le j/4$. Then (3) holds for every actual pattern. No agreement of conditional graphs is required since entire link stars are excluded.

A corresponding separation holds on **a fixed $W\subseteq N$** if $\Delta(L[W])\le D$ and every pattern has at least $\rho d$ centres in $A_U\cap W$ with $N_{F_U}(v)\subseteq W$, for fixed $\rho>0$, with the following adjustment. Measure separation between the sets of these eligible centres, use $n=|W|$, and allow constants to depend on $\rho$. Take all distances, stars and rows inside $L[W]$. Missing that restricted star suffices in (3) precisely because all conditional neighbours are included. Thus large degrees elsewhere need not be priced.

## 6. Scope

[Checks](paid_stars.py) exercise the actual output, the need to use the two size ranges separately, and the shared-neighbour probability calculation. This is a paper proof. It leaves open how to produce a useful deficit in the first place, how to handle unrestricted links at this recovery scale, and how to exploit an exponential family of actual exteriors.
