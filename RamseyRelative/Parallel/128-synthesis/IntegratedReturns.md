# Paying for returns across all sample sizes

[ExteriorFans](ExteriorFans.md) left open a case in which almost every obstruction uses **two** owners of a maximum. A single outside point can support many owner pairs. We charge it once at each sampling rate, then integrate. Its entire contribution costs at most $(\sqrt{\pi}/2+o(1))$ times its number of owner contacts. The strict inequality $\sqrt{\pi}/2<1$ matters.

Here are two consequences at a sufficiently large least failing cap $C$.

* In one induced region of order $\Omega(n)$ and frozen safe rank $c=\Omega(C)$ the two-owner alternative cannot be forced by scarcity of exterior blockers. On **every** safe maximum there, even after a common exterior veto of size $O(c^{1+\sigma})$, all but $o(c)$ owners individually have $\Omega(c/\log c)$ disjoint blockers wholly outside the maximum. This holds for every fixed $0\le\sigma<1-\sqrt{\pi}/2$.
* The same conclusion holds on the **full graph** under an explicit harmonic-average test on the original Ramsey differences. At least $\Omega(X/\log X)$ integers up to $X$ pass that test. We do not know that a least failing cap passes it.

All bare edges and triangles in this paper are evaluated in the original four-clique-free $G$, including inside the region. In particular we never charge newly bare edges as old obstructions. We use natural logarithms and the lower bound
$$
 M(c)\ge(1/2-o(1))c^2/\log c
$$
from [Hefty, Horn, King and Pfender, *Improving R(3,k) in just two bites*](https://arxiv.org/abs/2510.19718), with $M(c)=R(3,c+1)-1$. We also use the [classical order estimate](RankLoss.md#1-the-price-through-a-vertex). The finite test below needs neither asymptotic estimate.

## 1. One finite inequality for the entire price curve

Let $U\subseteq V(G)$ have order $N$ and frozen safe rank $c$. A safe set contains no original bare edge or triangle. Suppose a rank drop of $j$ in $U$ requires deleting at least $B_j$ points, with $B_0=0$. Fix any safe $S\subseteq U$, any $L\subseteq S$ of $m>0$ owners, and a veto $Y\subseteq U-S$. Write $O=U-(S\cup Y)$, $K=|S|+|Y|$. For each $i\in L$ let $q_i$ be the minimum number of points of $O$ hitting all blockers $F\subseteq O$ for which $\{i\}\cup F$ is an original bare edge or triangle. Put $Q=\sum q_i$. A maximal disjoint list supplies a cover of size at most twice the list length.

For $0<a<b<1$ and $D_p\sim\mathrm{Bin}(m,p)$,
$$
 \boxed{\displaystyle
 \int_a^b\frac{\mathbb E B_{D_p}}{p^2}\,dp
 \le K(1/a-1/b)+Q\log(b/a)
       +\frac{\sqrt\pi}{2\sqrt{1-b^2}}\,mc .}                    \tag{1}
$$

Choose each owner independently with probability $p$ to form $A$. Delete $S,Y$, the chosen covers, and each $x\in O$ tipping at least one edge in $G[A]$. Every remaining safe set can take back all of $A$. One-owner conflicts meet the covers, two-owner conflicts lose their tip, and $S$ was safe. Thus this actual deletion costs at least $B_{|A|}$. A violation of (1) gives some $A$ with a cheaper deletion.

For $x\in O$ let $r_x=|N_G(x)\cap L|$. Its neighbours in $L$ span at most $r_x^2/4$ edges by triangle-freeness. The events of missing at least one endpoint of each edge are decreasing and positively correlated for independent bits. For completeness, condition on the last bit, apply induction to two decreasing events, and use that their two conditional probabilities move in the same direction. Iterate with intersections. Thus the payment probability is at most
$$
 1-(1-p^2)^{r_x^2/4}
 \le 1-\exp\left(-\frac{p^2r_x^2}{4(1-b^2)}\right).
$$
Integrating this last bound against $dp/p^2$ even over $(0,\infty)$ gives $\sqrt\pi\,r_x/(2\sqrt{1-b^2})$ by integration by parts and the Gaussian integral. Finally $\sum_x r_x\le mc$ since every neighbourhood inside $U$ is originally safe. The other charges integrate directly. This accounts for the same tips and owners at all scales.

## 2. A region where the price is automatic

Assume $n>M(C)$ at the least failing cap. Write $z=\sqrt\pi/2$. Choose constants $0\le\sigma<1-z$ and $1<\lambda<2$ with $\lambda(1-\sigma)/2>z$. Maximize $N/c^\lambda$ over nonempty $U$ using **frozen** rank. Then
$$
 N\ge n(c/C)^\lambda,\qquad
 B_j=N[1-(1-j/c)^\lambda]
$$
are valid order and price bounds by comparing with the whole graph and every remainder. The full rank is $C$ by smaller-cap comparison. If $c<C$, intrinsic safety implies frozen safety, so $N\le M(c)$. Consequently $c=\Omega(C)$ and $N=\Omega(n)$ as in [RankLoss](RankLoss.md#3-finding-one-induced-region-with-all-the-prices). Explicitly $(c/C)^{2-\lambda}\gtrsim\log(2c)/\log(2C)$ first excludes $c\le\sqrt C$ and then bounds $c/C$ below. In particular $N\ge(1/2-o(1))c^2/\log c$.

For $m=\Omega(c)$, $K=O(c^{1+\sigma})$, take $a=c^{\sigma-1}\log^2 c$, $b=1/\log c$. For $0\le x\le1$, $1-(1-x)^\lambda\ge\lambda x-x^2$ by the tangent bound on $(1-x)^{\lambda-1}$ times $1-x$. Since $\mathbb E D_p^2\le mp+m^2p^2$, the left side of (1) is at least
$$
 \frac{Nm}{c}\left[(\lambda-1/c)\log(b/a)-(m/c)(b-a)\right].
$$
The fixed bill $K/a=o(mc)$. Hence
$$
 \frac{Q}{m}\ge
 \left(\frac{\lambda}{2}-\frac{z}{1-\sigma}-o(1)\right)
 \frac{c}{\log c}.                                                \tag{2}
$$
This holds on **every** positive-fraction sublist. Taking $L$ to be the owners below any fixed smaller constant in (2) shows that only $o(c)$ owners can fall below it. The factor two from a maximal disjoint list gives the asserted matching guarantee.

There is also a simultaneous allocation. For $0<\sigma<1-z$, greedily give one owner at a time $\lfloor c^\sigma\rfloor$ disjoint exterior blockers avoiding all earlier reservations. Stop when no further owner qualifies. The union of used points costs at most $2c^{1+\sigma}$, so (2) with that enlarged veto leaves only $o(c)$ unserved owners. The reservations are disjoint globally. Their union need not be safe.

## 3. An arithmetic obstruction at the original cap

For $0<\delta<1$ define
$$
 H_\delta(C)=
 \sum_{\lceil C^\delta\rceil\le j\le\lfloor C/\log C\rfloor}
       \frac{M(C)-M(C-j)}{j(j-1)}
$$
for large $C$. Take $U=V(G)$, $m=\Omega(C)$, $K=O(C^{1+\sigma})$ with $0\le\sigma<\delta$. Smaller-cap comparison permits $B_j=M(C)-M(C-j)$ since every intrinsic selection in the remainder is originally safe. Then
$$
 \boxed{\qquad H_\delta(C)\le (z+o(1))C+(Q/m)\log C.\qquad}         \tag{3}
$$
Indeed use $a=C^{-1+(\delta+\sigma)/2}$, $b=1/\sqrt{\log C}$. For $2\le j\le m$ the integral of $\Pr(D_p=j)/p^2$ over $(0,1)$ is $m/[j(j-1)]$ by the beta integral. For the displayed range the normalized density is beta with parameters $j-1,m-j+1$, the law of the $(j-1)$st smallest of $m-1$ independent uniforms. Below $a$ its mass is at most $(m-1)a/(j-1)=o(1)$ by Markov. Above $b$ its mass is $o(1)$ by Markov on the order statistic itself, of mean $(j-1)/m$. These bounds are uniform. Thus (1) bounds $(1-o(1))m H_\delta(C)$, with $K/a=o(mC)$. To get exactly (3), the errors in these two tail bounds must also be absorbed in the coefficient of $Q$. This holds since they sum to $O(1/\sqrt{\log C})$ while $\log(b/a)\le(1-\delta/2)\log C$.

Consequently $H_\delta(C)\ge(z+\eta)C$ for fixed $\eta>0$ forces the same large exterior lists on the full graph for every $\sigma<\delta$, by (3) on the low-cover owners. If instead a positive fraction have $o(C/\log C)$ covers, the average in (3) must be small. This uses no monotonicity of individual jumps.

## 4. How often the arithmetic test succeeds

Fix $0<\delta<1-z$ and $0<\eta<1-\delta-z$. For all large $X$ there are $\Omega_{\delta,\eta}(X/\log X)$ integers $C\le X$ with $H_\delta(C)\ge(z+\eta)C$.

Sum over $A=\lceil X/\log X\rceil\le C\le X$ with $X$ integral. Keep only $\lceil X^\delta\rceil\le j\le\lfloor X/\log^2 X\rfloor$, a common subrange. For each such $j$, telescoping gives
$$
 \sum_{C=A}^X [M(C)-M(C-j)]\ge j[M(X-j+1)-M(A-1)]
 \ge (1/2-o(1))jX^2/\log X .
$$
The common harmonic sum is $(1-\delta-o(1))\log X$, so the total is at least $(1-\delta-o(1))X^2/2$. On the other hand $M(C)-M(C-1)\le C+1$ by deleting a closed neighbourhood in a triangle-free extremizer. Hence $H_\delta(C)=O(X\log X)$. Caps below the test contribute at most $(z+\eta)X^2/2+O(X)$, proving the count. These are arithmetic candidates, with no assertion that a counterexample exists at any of them.

## 5. A safe allocation with a short completion in the region

In Section 2 fix any safe maximum $S$ of $U$ and any $W\subseteq S$ of order $\Omega(c)$. For fixed positive $\alpha,\beta$ with $2\alpha+2\beta<\sigma$, put $f=\lfloor c^\alpha\rfloor$, $t=\lfloor c^\beta\rfloor$. We can realize the [WholeBlockers records](WholeBlockers.md#1-result) on $f$ independent owners of $W$, with $t$ disjoint records each, **all** first blockers outside $S$, and a common originally safe $T\subseteq U-S$ with
$$
                            c-|T|=O(ft\log c).
$$
In particular every safe $(T-D)\cup A$ for a subset $A$ of the owners requires $|D\cap T|\ge t|A|$.

Choose $2\beta<\mu<\sigma-2\alpha$ and $1-\sigma<\xi<1-2\alpha-\mu$. Build $\lceil4f^2\rceil$ separated groups of $\lceil c^\mu\rceil$ whole blockers each. Initially exclude outsiders seeing more than $c^\xi$ points of $S$, costing at most $c^{2-\xi}$. After each group exclude its owner and all base neighbours of its blockers from the owner domain. Veto all its outside points and outside neighbours of its points and owner. As in [ExteriorFans](ExteriorFans.md#3-application-to-a-prescribed-maximum), this loses $O(c^{2\alpha+\mu+\xi})=o(c)$ possible owners and costs $O(c^{2-\xi}+c^{1+2\alpha+\mu})=O(c^{1+\sigma})$ exterior points. Thus (2) always supplies a group. The selection and disjoint assignment of [WholeBlockers, Section 4](WholeBlockers.md#4-selecting-records-with-no-shared-resources) require only neighbourhood safety, the frozen cap on $U$, separation and $c^\mu/3\ge(16t+1)^2$. In particular all second conflicts use actual entrants in $S$.

Let $B$ be the assigned first blockers' union. It is safe by separation and neighbourhood safety. Remove $S$ and the closed neighbourhood of $B$ inside $U$, costing $O(cft)$. The regional price satisfies $B_j\ge Nj/c$, so the remaining frozen rank is at least $c-O(ft\log c)$. Add $B$ to such a selection to obtain $T$. This completes the comparison with a linear cost in the number of records up to the logarithm.

## 6. Scope

The regional conclusion is unconditional under least failure. Its use of frozen conflicts gives actual witnesses in $G$, but its rank can be strictly below $C$. The full-cap test is conditional. It rules out the scarcity hypothesis of [SplitPairs](SplitPairs.md) at passing caps for a veto and covers within the stated budgets. Large disjoint lists alone do not give a single safe comparison set or prevent compensation. [Checks](integrated_returns.py) test the finite charges, integration weights and telescoping. This is a paper argument.
