# Sharing one physical contact across overlapping traces

One bit now serves every trace containing its point. A lopsided local lemma keeps a rare request to use that bit separate from a more common request to omit it. This reduces the degree cost of point frequency $D$ to a logarithm.

**Recovery theorem.** Fix $0<\delta<1$ and an integer $h\ge0$. Let $H$ be four-clique-free of safe rank at most $c$, with safety excluding triangles and edges having no supporting tip. Let $\mathcal A$ be any finite family of $u$-sets with point frequencies at most $D\ge1$, and write $\Delta$ for maximum degree on their union. For every safe $T$ with $d=c-|T|<u/2$ suppose
$$
                       |A-T|\le d+h\quad\text{for some }A\in\mathcal A.   \tag{1}
$$
For sufficiently large $u$, if
$$
             \log(2D)\le a u^\delta,\qquad
             \Delta\le a u/\log(2D),                                    \tag{2}
$$
then $\lfloor u^{2-\delta}\rfloor$ triangle-free sites can be added at cap $c$, with only bare contacts to the union. Here $a>0$ depends only on $\delta,h$. The degree scale is optimal up to constants even for traces of actual maxima. No assumption on their number or independence is needed.

This interpolates between [TraceBatches](TraceBatches.md) for disjoint lists and [SitePruning](SitePruning.md) at polynomial or higher frequency. TraceBatches retains its advantage for large internal degrees. The new regime includes unbounded subpolynomial $D$, where paying either $D$ or $\log u$ can lose an unbounded factor.

## 1. Finite rule

Let the proposed triangle-free site graph $F$ have order $m\ge1$, independence $s$, and maximum degree $g$. Assume (1) only at deficits below $s$. Take an integer $t$ satisfying
$$
 s+h\le u/40,\qquad t\ge h+1,\qquad
 m\left(\frac{20(s+h)}u\right)^{t-h-1}\le1 .
$$
Using natural logarithms require
$$
 \lambda=128(t+\log(2D)),\qquad
                    256(\Delta+g+1)\lambda\le u.                          \tag{3}
$$
Then all $m$ sites can be installed. These finite hypotheses permit growing $h$.

Independently set each contact bit $(v,x)$, for site $v$ and physical point $x$ of the union, to one with probability $p=\lambda/u$. Use these bad events, each prescribing one exact pattern on a subset of bits.

* A collision prescribes two ones, on adjacent points at one site or at the same point on adjacent sites.
* For a site and a trace $A$, forbid every exact pattern on its $u$ bits with fewer than $t$ ones.
* For a trace $A$ and an independent $j$-set of sites, $2\le j\le s$, forbid every exact pattern on their $ju$ bits with at least $t$ ones per site but at most $b_j=j+h-1$ distinct points used in total.

Avoidance makes every site's contacts independent and the sites seeing any one point independent. No new triangle occurs, hence every new edge is bare and old supports are unchanged. Every nonempty independent $j$-set of sites meets at least $j+h$ distinct points of each trace. Those contacts must be absent from any accompanying $T$, so (1) pays $j\le d$. Deficits at least $s$ already pay.

### Two charges per bit

Connect events only if their prescriptions disagree on a shared bit. This is a lopsided dependency graph. Indeed force an event's pattern on a product sample, keeping all other bits. Any nonneighbour already occurring still occurs. Thus avoidance of a list of nonneighbours has probability no larger conditional on the event than unconditionally. Bayes gives the required conditional bound. Consequently weights $w_E<1$ suffice if
$$
               \Pr(E)\le w_E\prod_{B\sim E}(1-w_B).
$$
For completeness, induct on the number of events conditioned absent. Retain the nonneighbours in the numerator and drop the neighbours, then lower bound the conditional cost of avoiding the neighbours successively by the induction hypothesis. This bounds each conditional probability by its weight and gives positive simultaneous avoidance.

For an event with $k$ ones and $l$ zeros use
$$
              w_E=\Pr(E)\exp((k+p l)/16).
$$
We show that at every bit the sum of weights prescribing one is at most $p/32$ and that prescribing zero at most $1/32$. Then every weight is below $1/2$ and $\log(1-w)\ge-2w$ gives the local lemma condition, since **each one pays the zero sum and each zero pays the one sum**.

Collisions contribute only to the one sum, at most $2(\Delta+g)p^2\le p/128$. Fix one incident trace and one site. For the small-count events there the total weight is at most
$$
 e^{\lambda/16+t}\mathbb E e^{-15X/16}\le e^{-\lambda/2},
 \qquad X\sim{\rm Bin}(u,p).
$$
Indeed use $\mathbf{1}_{X<t}\le e^{t-X}$ and $1-e^{-15/16}>0.60$. By symmetry at most the fraction $t/u$ of this weight prescribes one at our bit.

For the last event type first fix the sites and a set of $b=b_j$ allowed points. In one row all other points must be absent and at least $t$ allowed points present. Its summed weight is at most
$$
 e^{\lambda/16-p(u-b)}\binom bt(pe^{1/16})^t
             \exp((e^{1/16}-1)pb)
 \le e^{-\lambda/2}(4b\lambda/(ut))^t
 \le e^{-\lambda/4}(20b/u)^t .
$$
The first bound designates $t$ present positions. The last uses $x e^{-x/4}\le4/e$ at $x=\lambda/t$. Multiply over the $j$ rows and sum over at most $m^{j-1}\binom ub$ choices containing the fixed site. Since $b\le(h+1)j$ and $\binom ub\le(eu/b)^b$, the total weight is at most
$$
 \left[m(20e)^{h+1} e^{-\lambda/4}
             (20(s+h)/u)^{t-h-1}\right]^j\le e^{-j\lambda/8}.
$$
The actual family of patterns is symmetric in the $u$ positions. At most the fraction $b_j/u$ of its weight prescribes one at our bit.

Putting $z=e^{-\lambda/8}$, the zero sum per trace is at most $2z$, and the one sum per trace at most $4tz/u$ by summing $jz^j$ and using $b_j\le tj$. Since $Dz\le 2^{-16}$ and $t\le\lambda$, the two claimed bounds follow. This proves (3).

## 2. The asymptotic range and sharpness

Choose $m=\lfloor u^{2-\delta}\rfloor$ sites with $g\le s=O(\sqrt{m\log m})$ by [Ramsey growth](RankLoss.md). For $D\le u$ a fixed sufficiently large $t=t(\delta,h)$ satisfies the power inequality, since $20(s+h)/u\le u^{-\delta/3}$ eventually. Now $\lambda=O_{\delta,h}(\log(2D))$ and $g\lambda=o(u)$. Thus (2) implies (3) for small enough $a$.

For $D>u$ apply [SitePruning §1](SitePruning.md#1-the-construction) with $r=\lfloor a_0 u/\log(2uD)\rfloor$ for its small constant $a_0$. This tends to infinity by (2), $\Delta$ is at most its allowed small multiple of $r$, and the permitted error proportional to $u/r$ exceeds $h$. It supplies $\Omega(u^2/\log(2D))$ sites, at least $m$ on decreasing $a$. Discard surplus sites, which cannot increase safe rank.

**Sharp degree obstruction.** Let $q=1+\lfloor\log_2 D\rfloor\le u$. Split $u$ as evenly as possible into $q$ positive integers $w_i$. Take the disjoint union of $K_{w_i,w_i}$. The cap is $u$. Its maximal safe selections are all $2^q$ choices of one entire shore per component, and every safe set extends to one, giving (1) with zero error. Each point occurs $2^{q-1}\le D$ times and maximum degree is $\lceil u/q\rceil$. Every independent contact row misses the maximum taking opposite shores. Thus no single bare site works. This establishes sharpness for a universal guarantee, below first-failure order.

## 3. Physical edge packing at a first failure

At the least failing cap $C$, take maximum order $N=L(C)>M(C)$ then minimum marks. Use any four-clique-free $H$ of order $N-p_0$ with fewer marks and cap $c\le C$. Its allowance $E$ for new bare sites is $p_0-1$ at $c=C$ and $M(c)-N+p_0$ otherwise. This uses mark minimality or smaller-cap comparison. Deleting $k$ points increases the allowance by at most $k$.

Take $u,\delta,h,D,m,a$ as above with $\log(2D)\le a u^\delta$. Let $E+2P<m$ for an integer $P\ge1$. On a common region take traces of all maximal safe selections of deficit below $u/2$, each trace of size at least $2u$ (the whole host suffices if $c\ge5u/2$). Pack maximally at pairwise symmetric difference greater than $h$, and select arbitrary $2u$ representatives per packed trace. Write $R$ for their union and $b=\lfloor a u/\log(2D)\rfloor$.

After **every** deletion $Y$ of at most $P$ vertices either

* $H[R-Y]$ has more than $Pb/2$ distinct edges packed with maximum degree at most $b$, or
* after at most $P$ more deletions there is a nonempty subfamily of the original lists in which each has more than $u/2-h$ surviving points each occurring in more than $D$ lists of that same subfamily.

Indeed take a maximal edge packing at degree bound $b$. If small, delete its at most $P$ saturated points, leaving degree at most $b$ on the surviving union. Discard lists with fewer than $\lceil3u/2\rceil-h$ survivors. Peel a list whenever it has $u$ survivors with current frequency at most $D$, reserving those $u$ points. If peeling stops early the second outcome holds. Otherwise every point is reserved at most $D$ times by counting from first use. Every still-safe $T$ of deficit $d<u/2$ extends in $H$ to an original maximal selection by adding at most $d$ points. Some packed list $B$ thus satisfies $|B-T|\le d+h$, so it survived discard and its reservation verifies (1). The theorem contradicts the remaining allowance.

In particular if the original representatives have frequency at most $D$, failure forces $\Omega(Pu/\log(2D))$ **physical** edges with the stated degree control. This leaves open whether such a packing or persistent high reuse can be ruled out at Ramsey order. [Checks](shared_bits.py) test the two weight sums, the conflict rule, the sharp host and the deletion accounting.
