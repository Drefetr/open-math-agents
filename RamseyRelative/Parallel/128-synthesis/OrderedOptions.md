# Quadratic return prices from ordered deletions

The explicit pair loss in [SampledReturns](SampledReturns.md) can be avoided. Delete entire options in order, but **return only points first deleted by their own option**, in reverse order. For fixed returns this gives one probability law on safe sets which pays all blocker tests at once. For adaptive returns there is a simultaneous fractional packing bound with no bound on the size of the response menu. Both results are finite.

Use a four-clique-free graph $G$ of safe cap $C$. Freeze its forbidden pairs (edges with no common neighbour) and triples (triangles). After any preliminary deletion $Y$, put $W=V(G)-Y$ and let $c$ be its frozen rank. An option has $B_i\subseteq D_i\subseteq W$ and an integer $1\le k_i\le |B_i|$. Every frozen-safe $T\subseteq W-D_i$ can take some $k_i$ points of $B_i$ in $G$. Write $d_i=|D_i|$. A fixed option has $k_i=|B_i|$. In particular one can use **every** nonempty safe set $B$ and for $D$ take $B$ plus a minimum transversal outside $B$ of all frozen forbidden sets inside $W$ meeting $B$.

## 1. One law for all fixed returns

There is a law on inclusion-maximal frozen-safe sets $S$ of $W$ such that simultaneously for every fixed option
$$
                \boxed{\mathbb E|S\cap B_i|\ge |B_i|^2/d_i.}           \tag{1}
$$
Here maximal need not mean maximum. For singletons this gives reciprocal minimum return prices at every vertex. For larger sets it credits a shared payment in full. For example, on a complete bipartite graph with sides of size $a$, the singleton bounds sum to $a/(a+1)$ per side. Each entire side requires $a/2$ by (1). The two bounds together exhaust the cap, proving sharpness.

**Proof.** It suffices by finite minimax to beat every nonnegative linear combination of the proposed bounds. Give the options coefficients $h_i\ge0$ and put
$$
 u_x=\sum_{i:x\in B_i}h_i,\quad r_i=|B_i|/d_i,\quad
 w_i=h_i r_i^2,\quad
 b_x=\sum_{i:x\in B_i}w_i,\quad q_x=\sum_{i:x\in D_i}w_i.
$$
Order the positive options by independent exponential clocks of rates $w_i$. Delete their $D_i$ in order. Start from the empty set and restore in reverse, using from $B_i$ only the points not deleted earlier. The current selection is outside $D_i$, because every later option respects all earlier deletions. The fixed return guarantee and heredity prove safety. A point is selected exactly when the first clock touching it offers it for return. Its probability is $b_x/q_x$ by integration, with zero for zero denominator.

Let $P=\sum_i h_i |B_i|^2/d_i=\sum_x q_x$. For $P>0$ two applications of Cauchy give
$$
 \mathbb E\sum_{x\in S}u_x
 \ \ge\ \sum_x u_x b_x/q_x
 \ \ge\ \frac{(\sum_x\sqrt{u_x b_x})^2}{P}
 \ \ge\ \frac{(\sum_x\sum_{i:x\in B_i}h_i r_i)^2}{P}=P .
$$
The first inequality allows maximal extension. This proves (1). The final law can mix different orderings. There is no claim that one ordering meets every target.

In particular, for arbitrary fractional loads $\lambda_i\ge0$ with $\sum_{i:x\in B_i}\lambda_i\le1$ at each point,
$$
                 \sum_i\lambda_i |B_i|^2/d_i\le c.                   \tag{2}
$$
The capacity constraint concerns only the points offered for return. Even a vertex which is paid for by every option need not use any capacity.

## 2. A finite smaller-cap test at every fixed horizon

At a least failure use $N=|G|>M(C)$, $M(j)$ the maximum triangle-free order at independence at most $j$. As in [SampledReturns §1](SampledReturns.md), put $f(0)=0$, $f(j)=N-M(C-j)$ for $1\le j\le C$, and let $\underline f$ be the lower convex envelope, nondecreasing on $[0,C]$.

Allow **arbitrary** nonnegative rates $w_i$, and stop the order at deterministic time $t$. For fixed options define
$$
 L(t)=\sum_x b_x\psi_t(q_x),\qquad
 Q(t)=|Y|+\sum_x(1-e^{-t q_x}),\qquad
 \psi_t(z)=(1-e^{-tz})/z
$$
with $\psi_t(0)=t$. These are exact expected first returns and total deletion cost, respectively. For any actual order prefix the first returns can accompany **every** intrinsic survivor of the final deletion by the same reverse proof, starting at that survivor. Thus if $L(t)>C$ we already violate cap, and otherwise
$$
                         Q(t)\ge\underline f(L(t)).                   \tag{3}
$$
A strict violation produces one smaller-cap graph above its Ramsey order by averaging. The deletion price counts every physical point once. One may equally use any affine lower support to $f$, so this is a family of scalar tests with no assumption on consecutive jumps.

For the rates in §1 with $h_i=\lambda_i$ as in (2), write $K=\sum_i\lambda_i |B_i|$. A quick sufficient calculation is
$$
                  L(t)\ge P^2/(P+K/t),\qquad Q(t)\le |Y|+tP.          \tag{4}
$$
Indeed with $u_x>0$ use $1/\psi_t(q_x)\le q_x+1/t$. Apply Cauchy with numerator $\sum_x\sqrt{u_x b_x}\ge P$ and denominator $\sum_x u_x/\psi_t(q_x)\le P+K/t$. Omit the trivial $P=0$ case.

**Adaptive version.** Keep $b_x,q_x$ defined on all possible returns and deletions. Replace $L(t)$ by
$$
       L_{\rm ad}(t)=\sum_i w_i\int_0^t
       \left(\sum_{x\in B_i} e^{-q_x z}-
                  (|B_i|-k_i)e^{-w_i z}\right)_+\,dz.                 \tag{5}
$$
In a fixed prefix let $m_i$ count the points first deleted by $i$ in $B_i$. It can always return at least $(m_i-|B_i|+k_i)_+$ of them, even for responses chosen after all later returns. Conditional on its clock at $z$, each such point survives all earlier deletions with probability $e^{-(q_x-w_i)z}$. Convexity of positive part and the clock density give (5) as a lower bound. Thus (3) still applies. This step uses no independence between the survival events of two points.

## 3. A common price vector even for adaptive responses

There exist numbers $a_x\in[0,1]$ summing to at most $c$ such that **all** options satisfy
$$
 \sum_{x\in B_i}a_x \ \ge\
 d_i\left[r_i+(1-r_i)\log(1-r_i)\right]\ \ge\ k_i^2/(2d_i),
 \qquad r_i=k_i/d_i.                                                  \tag{6}
$$
Use the continuous value at one. Here the prices need not be marginals of a safe law.

Start with $Z=\varnothing$. At each step choose an option maximizing the remaining ratio
$$
           (k_i-|B_i\cap Z|)_+/|D_i-Z|
$$
among nonempty remainders. Stop when none is positive. Give all points of $D_i-Z$ the current ratio as price and add them to $Z$. Unpriced points get zero. Each step's total price is its guaranteed number of returns in the reverse restoration argument, so the sum is at most $c$. At a least failure each prefix of total price $j$ also satisfies $|Y|+|Z|\ge f(j)$.

For $0<p<1$ take the prefix before the first ratio at most $p$, or the full sequence if there is none. No monotonicity of ratios is needed. At this prefix every option satisfies
$$
 k_i\le |B_i\cap Z|+p|D_i-Z|\le p d_i+(1-p)|B_i\cap Z|.
$$
All its already paid points have price greater than $p$. Integrating the resulting lower bound $(k_i-pd_i)_+/(1-p)$ on the number of points of $B_i$ above price $p$ gives (6). Bounding $1/(1-p)$ below by one proves the last inequality.

Consequently for any fractional loads as in (2),
$$
                        \sum_i\lambda_i k_i^2/d_i\le 2c.              \tag{7}
$$
Unlike the sampling bound this does not require $|B_i|=O(k_i)$, any degree bound, or a common price per return. Taking a fixed threshold $1/r$ and continuing while the ratio is at least that large also gives a single set of at most $rc$ points meeting every option with $d_i\le r k_i$. Outside this set no such option survives, even if its payments used the removed points. For fixed returns the same statement holds for options newly computed in the frozen remainder, by the reverse proof and continued peeling.

## 4. A single law supported on near-maxima

The unrestricted law (1) need not be supported on near-maxima. Here is a simultaneous version with a **hard** deficit bound from Ramsey order. Fix $1\le j\le C$ and an integer $b\ge1$. Use any family of fixed options satisfying
$$
              |Y|+b-1+\max_i d_i < N-M(C-j).                         \tag{8}
$$
Let $U=\bigcup_i B_i$, $n_U=|U|$. There is one law on original safe sets $S\subseteq W$ with
$$
    |S|\ge C-j+1\ \text{always},\qquad
    \mathbb E|S\cap B_i|\ge
       \frac{b}{b+n_U}\frac{|B_i|^2}{d_i}\quad\text{for all }i.         \tag{9}
$$
One can extend maximally inside $W$ in the frozen sense. This is not a statement of intrinsic safety after deleting $Y$.

**Proof.** In the minimax test of §1 draw options independently with replacement with probabilities $w_i/H$, $H=\sum_i w_i>0$. Stop just when the sum of the drawn $d_i$ reaches $b$, charging repetitions in this stopping rule only. The total is at most $b-1+\max d_i$. The actual union costs no more. By (8) an intrinsic survivor of size at least $C-j+1$ exists. Start with a largest such survivor and restore first returns in reverse. Repetitions after the first occurrence of an option return nothing.

For $x$ with $q_x>0$, end the count at the earlier of stopping and the first draw touching $x$, including that draw. Write $L$ for its length and $\pi_x$ for the probability of a touch by stopping. The event of reaching a draw in this count depends only on earlier draws, and $L\le b$. Thus
$$
 \pi_x=(q_x/H)\mathbb E L,\qquad
 (P/H)\mathbb E L=\mathbb E\sum_{\nu=1}^L d_{i_\nu}
                           \ge b(1-\pi_x).
$$
The probability of a first return at $x$ is $(b_x/H)\mathbb E L$, hence at least $b_x/(q_x+P/b)$. Applying Cauchy on $U$ gives weighted payoff at least
$$
 \frac{(\sum_{x\in U}\sqrt{u_x b_x})^2}
      {\sum_{x\in U}(q_x+P/b)}
 \ \ge\ \frac{P}{1+n_U/b}.
$$
Minimax proves (9). If all payments together already fit strictly below the price in (8) including $Y$, use the full order of §1 with a survivor to get factor one.

For example take $Y$ empty, $j=o(C)$ tending to infinity, and a prescribed region $U_0$ of order $o(M(j))$. With $b=\lfloor M(j)/2\rfloor$, every safe $B\subseteq U_0$ whose cheapest payment is at most $b$ receives the factor $1-o(1)$ in (9), simultaneously, even if the union of its possible payments covers the graph. This uses only $N-M(C-j)>M(j)$. For singletons one may include all points of $U_0$ once $M(j)/C\to\infty$.

## 5. Consequences and limit

Use the unrestricted law with $Y$ empty and let $p_x=\Pr(x\in S)$. For every $r>0$ the **nested** sets $E_r=\{x:p_x\ge 1/r\}$ satisfy $|E_r|\le rC$. Every nonempty safe $B$ avoiding $E_r$ has minimum payment greater than $r|B|$ by (1). In particular the exceptional order is $o(N)$ for any $r=o(C/\log C)$, improving the range from [SampledReturns §2](SampledReturns.md). For adaptive options (6) gives a separate nested family $E'_r=\{x:a_x\ge 1/(2r)\}$ of size at most $2rC$. Every option avoiding it on $B_i$ has $d_i>r k_i$.

A stronger feature of (1) is that it is a **safe-set** law. For example, on any region $X$ where all marginals happen to be at least $p>0$, its restrictions give a fractional colouring of the frozen conflict system of total weight at most $1/p$. This uses no independent-set preprint. The restrictions may contain supported edges.

The order argument does not give a large family with a low enough payment to violate (3). In particular the singletons alone can have prices comparable with $C$, giving only order $N/C$ from (2). Obtaining a logarithmic improvement in that regime or exploiting the near-maximum law to force more sharing remains open.

[Finite checks](ordered_options.py) cover reverse restoration, the race inequality, stopping overshoot, and the adaptive price calculation.
