# Full quadratic quotas for adaptive returns

Both distribution theorems of [OrderedOptions](OrderedOptions.md) extend to **arbitrary adaptive menus with the same constants**. The full-order proof uses a single product maximizer. The near-maximum proof needs a different argument. We round the budget first and optimize the returns against the actual exterior. This gives a separate sufficient test for a funded cap drop.

Use one four-clique-free $G$ of order $N$ and safe cap $C$. Safe sets avoid triangles and bare edges. Pay $Y$ first, put $W=V(G)-Y$ and use the forbidden sets frozen in $G$ throughout, except when explicitly invoking intrinsic rank. The finite family of options consists of
$$
     B_i\subseteq D_i\subseteq W,\qquad 1\le k_i\le |B_i|,
     \qquad d_i=|D_i|.
$$
Every safe $T\subseteq W-D_i$ must admit $k_i$ points of $B_i$ whose union with $T$ is safe. These points can depend on $T$. No common response across options is assumed. One may include every eligible option.

## 1. Exact simultaneous quotas and local exchanges

There is one law on maximal safe $S\subseteq W$ such that
$$
                    \mathbb E|S\cap B_i|\ge k_i^2/d_i                  \tag{1}
$$
for all options. The result holds for any finite hereditary system containing the singletons.

Indeed take the convex hull of the indicator vectors of safe subsets of $W$. Choose $p$ maximizing $\prod_{x\in W}p_x$. Assume $W$ nonempty. Uniform singletons give positive product. Differentiating $\sum_x\log p_x$ towards any safe set gives $\sum_{x\in S}1/p_x\le |W|$. Draw $S$ from any representation of $p$. The expectation is $|W|$, so **every support set maximizes this same weighted sum**, and is maximal.

On each such $S$ choose any $k_i$-point response $A_i(S)$ to $S-D_i$. Optimality implies
$$
        \sum_{x\in A_i(S)}1/p_x\le \sum_{x\in S\cap D_i}1/p_x .
$$
Writing $a_{ix}=\Pr(x\in A_i(S))$, averaging and applying Cauchy gives
$$
        \sum_{x\in B_i}a_{ix}^2/p_x
           \le \sum_{x\in B_i}a_{ix}/p_x\le d_i,\qquad
        k_i^2\le p(B_i)d_i,                                          \tag{2}
$$
where $p(B)=\sum_{x\in B}p_x$. This proves (1). In particular $\sum_i\lambda_i k_i^2/d_i\le\mathbb E|S|$ for fractional loads $\sum_{i:x\in B_i}\lambda_i\le1$, $\lambda_i\ge0$. This removes the factor two in the adaptive packing bound.

There is an exact charge for dependence on the exterior. With $z=k_i/p(B_i)$,
$$
 d_i-k_i^2/p(B_i)=
 \mathbb E\left[\sum_{x\in S\cap D_i}1/p_x-\sum_{x\in A_i(S)}1/p_x\right]
 +\sum_{x\in B_i}\frac{a_{ix}(1-a_{ix})+(a_{ix}-zp_x)^2}{p_x}.          \tag{3}
$$
In fact the last numerator is $\mathbb E(\mathbf1_{x\in A_i(S)}-zp_x)^2$. Thus equality in (1) requires $k_i=|B_i|$, constant marginals there and weighted ties on every exchange. For a proper adaptive option there is strict slack even if its chosen response happens to be constant.

## 2. The same guarantee with a hard Ramsey budget

Write $M(r)$ for the triangle-free Ramsey order at independence at most $r$, $M(0)=0$. Assume the smaller-cap comparison at all ranks below $C$ and $N>M(C)$. Choose an integer $1\le j\le C$, a nonempty family as above and integer $b\ge1$ with
$$
                 |Y|+b-1+\max_i d_i<N-M(C-j).
$$
Put $U=\bigcup_i B_i$. There is one law on safe $S\subseteq W$ with
$$
    |S|\ge C-j+1\quad\text{always},\qquad
    \boxed{\ \mathbb E|S\cap B_i|\ge
                  \frac{b}{b+|U|}\frac{k_i^2}{d_i}\quad\text{for all }i.\ }   \tag{4}
$$
The proof credits only points returned from the paid union. Their credited number in each outcome is at most $j-1$. More precisely the law can be taken on pairs $(T,R)$ with $T$ an intrinsic survivor of size at least $C-j+1$, $R$ inside the deletion outside $Y$, $S=T\cup R$ safe in $G$, and **(4) valid with $R$ in place of $S$ in the expectation**.

### Rounding with one last payment

Given nonnegative real intensities $l_i$ with $\sum_i d_i l_i=b$, draw integer counts $m_i$ satisfying
$$
 \mathbb E m_i=l_i,\quad \mathbb E m_i m_h\le l_i l_h\ (i\ne h),
 \quad \mathbb E m_i^2\le l_i^2+l_i,\quad
                 \sum_i d_i m_i\le b-1+\max_i d_i.                     \tag{5}
$$
Keep the integer parts. On two remaining fractional coordinates move along the line of constant weighted sum to either boundary of their unit square, with probabilities preserving their means. Their product is concave on this line. All other pair products have unchanged conditional expectation. Each step fixes a coordinate. Round the last fractional coordinate to a bit with its given mean. Its upward cost is strictly less than its full price. Integrality gives (5), including the case with no last fraction. Each count has variance at most $l_i$.

### Local optimization after the draw

Pay $D=\bigcup_{i:m_i>0} D_i$, put $n_x=\sum_{i:x\in D_i}m_i$, and take **any** safe $T\subseteq W-D$. Fix nonnegative rewards $u_x$. Among $R\subseteq D$ making $T\cup R$ safe choose one maximizing $\sum_{x\in R}u_x/n_x$. For each drawn option apply its guarantee to $(T\cup R)-D_i$. This is why the menu must work on the original frozen constraints. Any response $A_i$ gives
$$
     \sum_{x\in A_i}u_x/n_x\le\sum_{x\in R\cap D_i}u_x/n_x .
$$
Multiply by $m_i$ and sum. Each point of $R$ is charged exactly its reward, even with repeated options and arbitrary overlaps. For any positive coefficients $s_i$ on the active indices, Cauchy gives
$$
 \left(\sum_i m_i s_i k_i\right)^2
       \le u(R)\sum_i m_i s_i^2\sum_{x\in B_i} n_x/u_x.              \tag{6}
$$
Here require $u_x>0$ on the active $B_i$. Use Cauchy over the actual responses first, and enlarge only the reciprocal sum to $B_i$. There is no step taking their union.

Put $q_x=\sum_{i:x\in D_i}l_i$. By (5), $\mathbb E[m_i n_x]\le l_i(1+q_x)$ on $B_i$. Applying Cauchy also across draws gives
$$
 \left(\sum_i l_i s_i k_i\right)^2
       \le \mathbb E u(R)\sum_i l_i s_i^2\sum_{x\in B_i}(1+q_x)/u_x.    \tag{7}
$$
Terms with zero intensity are omitted. All inequalities hold regardless of how $T$ is chosen after seeing the draw.

### Minimax and a regional improvement

In fact replace the right side in (4) by
$$
               k_i^2/e_i,\qquad e_i=|D_i\cap U|+(|U|/b)d_i.         \tag{8}
$$
Give these targets arbitrary coefficients $h_i\ge0$, not all zero. Use
$$
 u_x=\sum_{i:x\in B_i}h_i,\quad P=\sum_i h_i k_i^2/e_i,\quad
 l_i=L h_i(k_i/e_i)^2,\quad s_i=e_i/k_i,
$$
where $L$ makes $\sum d_i l_i=b$. The left side of (7) is $(LP)^2$. The factor multiplying $\mathbb E u(R)$ is at most
$$
         L\left(|U|+\sum_{x\in U}q_x\right)
          =L\sum_i l_i e_i=L^2 P.
$$
Thus $\mathbb E u(R)\ge P$. For each draw the intrinsic remainder has order above $M(C-j)$, so we may choose $T$ as asserted. Finite minimax over the feasible pairs $(T,R)$ now gives one law for all targets. Only the testing strategies depend on $h$. Since $e_i\le (1+|U|/b)d_i$, this proves (4). At large budgets the main price can be just the part of the payment falling back on the return region.

## 3. Turning the gain into a single smaller-cap graph

No averaging over possibly incompatible exterior choices is needed. For any integer multiset of options let $D,n_x$ be as above. For each drawn option let $H_i$ be the sum of the $k_i$ largest $n_x$ on $B_i$. With unit rewards keep the sum in (6) on the actual response, bound it by $H_i$, and take $s_i=k_i/H_i$. For **every** surviving $T$ this gives at least
$$
                \left\lceil\sum_{i:m_i>0} m_i k_i^2/H_i\right\rceil    \tag{9}
$$
returns. Thus the induced remainder after the distinct deletions drops by at least this much. In particular, if (9) is at least $j$ and $|Y|+|D|<N-M(C-j)$ we have a contradiction. This test allows paying for common points just once.

For a fractional sufficient test use any $l_i$ as in (5) and take unit rewards in (7). Writing $G_i=\sum_{x\in B_i}(1+q_x)$, take $s_i=k_i/G_i$. The same argument applies to the minimum over exterior choices for each draw, so some draw guarantees at least $\lceil\sum_i l_i k_i^2/G_i\rceil$ returns uniformly. Under the order hypothesis in §2 this implies
$$
      \sum_i l_i k_i^2/G_i\le j-1,\qquad
      \sum_i\lambda_i k_i^2/e_i\le j-1                              \tag{10}
$$
for every fractional load from §1. The second inequality follows from (8) applied to $R$, not to all of $S$.

**Shared exterior payments.** For any $P_0\subseteq W-U$, move $P_0$ into $Y$ and replace $D_i$ by $D_i-P_0$. No response hypothesis changes, as the allowed exterior of every option only shrinks. Use the new prices and budget in (8) and (10). In particular the term $|D_i\cap U|$ never charges these exterior payments. If $|U|=o(b)$, (8) gives $(1-o(1))k_i^2/d_i$ or better on one near-maximum law, with an unbounded improvement over this benchmark when also $|D_i\cap U|=o(d_i)$.

For a direct screen on the original graph choose any nonempty region $U$, and for each $x\in U$ take $B_x=\{x\}$ and $D_x$ consisting of $x$, its remaining original bare neighbours and a cover of its remaining original link after $Y$. Applying (10) with unit loads and Cauchy gives
$$
 \sum_{x\in U}|D_x\cap U|+\frac{|U|}{b}\sum_{x\in U}|D_x|
                       \ \ge\ \frac{|U|^2}{j-1}\qquad (j>1).          \tag{11}
$$
This uses exactly the hypothesis of §2, so the largest chosen payment must fit its budget. Each cover can minimize its own weighted cost subject to that limit. At $j=1$ even one eligible option is impossible. The internal and external terms in (11) can still be large. In particular, neither small internal density alone nor a bound of $C+1$ per singleton forces a contradiction.

## 4. Controls and limitation

On $a$ disjoint four-cycles choose one edge per cycle as $B_i=D_i$, $k_i=1$. The opposite edge allows either singleton but forces different responses. Neither endpoint works as a fixed return. Taking all options once gives exactly $a$ in (9), the true drop from cap $2a$ to $a$. This checks the adaptive use of the exterior. The example is below Ramsey order. Balanced complete bipartite graphs from [OrderedOptions §1](OrderedOptions.md) still force the coefficient in (1) to be sharp on fixed options.

The hard budget matters. On a star with at least two leaves the unique maximum consists of all leaves. The centre has positive full-law quota with its closed neighbourhood as payment but zero marginal on every maximum. The first-failure order assumption in §2 is what lets us impose a size floor.

These results supply the adaptive law and an explicit order test. They do not prove the existence of menus violating (9) or (10) at a first failure. [Checks](adaptive_quotas.py) test the rounding moments, conditional exchanges and order-independent gain on small controls.
