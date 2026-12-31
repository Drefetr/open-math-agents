# Paying for reverse assignments across deficit scales

The planted tips in [JointTips](JointTips.md) can cost less in omissions than the deficit of the selection containing them. Here we let Ramsey order choose the selection **after deleting expensive contacts**. If no scale gives a large assignment, the same contacts must pay for all scales. This yields a logarithmically weighted Ramsey difference test. On passing scales the omission bill exceeds the actual deficit, with distinct second witnesses in that very selection.

This is conditional on the Ramsey differences at the original cap. It uses neither monotonicity of the individual jumps nor a four-clique-free independence estimate.

## 1. One distribution of contacts

Use the [cleared cut](ExteriorContacts.md#1-one-clearing) of a stalled original safe maximum $S$ of size $C$ at the least failing cap, with exterior $O$ of size $n-k$ and $n>M(C)$. For $x\in O$ let $J_x=G[N(x)\cap S]$ and let $a_x$ be its number of nonisolated points. Write
$$
    A=\sum_{x\in O} a_x\le C^2,\qquad
    K_D=(n-k-M(C-D))_+ .
$$
The bound on $A$ follows from neighbourhood safety. The union $J(T)$ of the edges of the $J_x$ for $x\in T$, on all of $S$, is triangle-free. For every originally safe $T\subseteq O$,
$$
                         \alpha(J(T))\le C-|T|.                  \tag{1}
$$
Indeed an independent subset can join $T$ because all mixed conflicts use two base points. Also every deletion of fewer than $K_D$ exterior vertices leaves an intrinsically safe selection of size greater than $C-D$ by smaller-cap comparison. Such selections are originally safe.

Call a depth $D$ successful at width $p$ if one originally safe $T\subseteq O$ with $|T|>C-D$ contains $D$ different owners, each tipping $p$ edges on $S$, with all $Dp$ edges a matching. Here $D,p$ are positive integers. A failure means that no such selection exists.

**Finite tail bound.** Put $m=\lfloor C/2\rfloor$. Let $E_D$ be any lower bound on the number of edges of a triangle-free graph on $m$ vertices with independence number at most $2D$. Suppose $2Dp\le C/2$. At every failed depth,
$$
           \left|\{x\in O:a_x\ge E_D/(2pC)\}\right|\ge K_D.     \tag{2}
$$

Delete precisely the indicated points. If this costs less than $K_D$, take an intrinsic maximum $T$ in the remainder. Greedily assign $p$ disjoint edges per owner, avoiding all previously assigned endpoints, until stuck. The processed owners $P$ number fewer than $D$ by failure. Remove their endpoints from $S$ and restrict to any $m$ points left. For each $x\in T-P$ a maximal matching there has fewer than $p$ edges. Its endpoints cover that link, so the link has at most $2p a_x$ edges. Their union has fewer than $E_D$ edges, yet by (1) its independence number is at most $2D$. This is impossible. The argument for positive $E_D$ suffices, since (2) is automatic for $E_D=0$.

For a completely elementary finite test one may take $E_D=\max(0,m(m/(2D)-1)/2)$ by the random ordering bound. A stronger asymptotic choice, uniform for $C/D$ sufficiently large, is
$$
                 E_D=c\,\frac{C^2}{D}\log(C/D)                  \tag{3}
$$
with an absolute $c>0$ by the [triangle-free average degree proof](ExteriorContacts.md#3-a-higher-contact-scale-for-near-maxima). Only this triangle-free estimate is needed for the logarithmic weight.

## 2. Joint price, including varying widths

Take any collection of failed depths, possibly with different widths $p_D$, satisfying the finite hypotheses. Sort their positive thresholds $z_D=E_D/(2p_DC)$ into increasing order $z_1,\ldots,z_s$, carrying along the corresponding $K_i$ and putting $z_0=0$. Then
$$
              \boxed{\sum_{i=1}^s(z_i-z_{i-1})
                                \max_{j\ge i}K_j\le A.}         \tag{4}
$$
At every level between consecutive thresholds at least the indicated number of points reach the level by (2). Integrate the counting function. In particular repeated use of one expensive point never costs more than its actual contact count.

Consider powers of two $D$ with $C/D$ sufficiently large, and a common width $p$ with $4Dp\le C$ on the range. For any subfamily $\mathcal F$ of failures the thresholds from (3) at least double in increasing order. Hence
$$
  \boxed{\quad \sum_{D\in\mathcal F}
        \frac{K_D}{D}\log(C/D) \le \frac{4pA}{cC}\le \frac{4pC}{c}.\quad} \tag{5}
$$
This also works with $p$ inside the sum as a divisor $p_D$ and right hand side $4A/(cC)$ if $p_D$ is nondecreasing with $D$. It does not require the maximizing selections at different depths to agree.

### A criterion on the original Ramsey sequence

Fix $g<\delta<\beta<1$ with $k=O(C^{1+g})$ and $g\ge0$. Take all powers of two in $[C^\delta,C^\beta]$ and put
$$
 W(C)=\frac1C\sum_D \frac{M(C)-M(C-D)}{D}\log(C/D).
$$
Replacing the differences by $K_D$ loses at most $O(k\log C/C^{1+\delta})=o(1)$ in this normalized sum. Thus if $W(C)\to\infty$ along candidate failures, there is a successful depth of width $\Omega(W(C))$. Indeed take $p=\lfloor cW(C)/8\rfloor$ in (5). The size restriction holds since $W(C)=O(\log^2 C)$ by $M(j)-M(j-1)\le j+1$, obtained by removing a closed neighbourhood from a triangle-free extremizer.

In particular, if $M(C)-M(C-D)\ge \gamma CD/\log C$ for a fixed $\gamma>0$ on a positive fraction of these dyadic depths, then all but $O_{\beta,\gamma}(p)$ of those depths succeed at width $p$. This follows directly from (5), since $k=o(CD/\log C)$ uniformly there. Some positive fraction therefore succeed even at width $\lfloor c' \log C\rfloor$ for sufficiently small fixed $c'>0$. Conversely, resistance at any fixed width requires a bounded $W(C)$. On this polynomial range the unweighted sum $\sum_D (M(C)-M(C-D))/D$ must then be $O(C/\log C)$.

## 3. Comparing with the actual deficit

Let $d=C-|T|<D$ for a successful selection. Insertion of any subset $P$ of its designated owners into $S$ costs at least $p|P|$ omissions, since the pairs are disjoint. In particular the full bill $pD$ exceeds $pd$. The designated owners coexist in $T$ but need not be independent.

For $p\ge16$ take one start per assigned pair. A maximal disjoint family of triangles on two starts and a point of $T$ outside the owners has size $u$ satisfying
$$
                3u\ge Dp-D-d .
$$
The unused starts can accompany the remaining nonowners by maximality and the cut identity. Charge each triangle to one of its starts and reserve both full pairs. As in [ReverseStars](ReverseStars.md#3-mixed-records-inside-one-selection), at least $D/8$ owners obtain at least $p/8$ charges each. Even this subfamily has an omission bill of at least $Dp/8>d$ using its original assignment. For any inserted subfamily the same per-owner price applies. Independent thinning is possible by triangle-freeness on $T$, but the total bill after thinning need not beat $d$.

This is a statement about two simultaneous safe selections. The inequality $pD>d$ by itself does not increase order or force the insertion of the owners.

## 4. How restrictive is the arithmetic hypothesis?

**Unconditional frequency for the numbers.** At least $\Omega_{\delta,\beta}(X/\log X)$ integers $C\le X$ have $W(C)\ge c''\log C$ for some fixed $c''>0$. This is a statement about the Ramsey sequence alone. For $A_0=\lceil X/\log X\rceil$, sum over $A_0\le C\le X$, using only dyadic $D$ in $[X^\delta,A_0^\beta]$. There are $\Theta(\log X)$ such depths, and for each
$$
 \sum_{C=A_0}^X [M(C)-M(C-D)]
 \ge D[M(X-D+1)-M(A_0-1)]
 =\Omega(D X^2/\log X)
$$
by telescoping and [classical Ramsey growth](RankLoss.md#1-the-price-through-a-vertex). The weight $\log(C/D)/(CD)$ is at least a constant times $\log X/(XD)$. Hence the sum of $W$ is $\Omega(X\log X)$. Use the $O(\log^2 X)$ individual upper bound and take $c''$ small.

**Separation from the older scalar test.** Use the integer increments of the [reversed-block control](LinearCore.md#4-why-growth-alone-cannot-close-the-gap), changing the reversed length at powers of four $N$ to $\lfloor N^\lambda\rfloor$, where $\max(g,1/2)<\lambda<\delta<\beta<1$. Explicitly the ordinary increments are $b_i=3+\lfloor i/\log(i+e^4)\rfloor$ with first increment changed to two. At each sufficiently large block end replace the final $L_N$ increments by $b_{L_N},\ldots,b_1$, where $L_N=\lfloor N^\lambda\rfloor$. Write $F$ for the cumulative sum. The same interval proof gives strict superadditivity with the unit bonus: in $(k,k+j]$ for $j\le k$ there is at most one replaced segment, whose $r$ entries pay at least the first $r$ ordinary terms. The other terms have indices above $j$. The changes cost $o(N^2/\log N)$ cumulatively, so $F(N)\sim N^2/(2\log N)$.

At these block ends, for $N^\delta\le D\le N^\beta$ the ordinary part alone pays $(1-o(1))ND/\log N$ uniformly. Hence $W_F(N)=\Omega(\log N)$. Yet for every fixed $0<\eta<1$ the [earlier harmonic sum](IntegratedReturns.md#3-an-arithmetic-obstruction-at-the-original-cap) on $[N^\eta,N/\log N]$ is at most $(1-\lambda+o(1))N$, below its $\sqrt{\pi}/2$ threshold. Indeed up to $L_N$ the differences are $O(j^2/\log(2+j))$, giving $o(N)$ in that sum. Thereafter each difference is at most $(1+o(1))jN/\log N$ and the remaining harmonic length is at most $(1-\lambda+o(1))\log N$. This separates the numerical hypotheses. The two tests give different graph conclusions.

**Limit.** With the original reversed length $\lfloor N/\log N\rfloor$ instead, all tested depths are inside the reversal and $W_F(N)=O_{\delta,\beta}(N^{\beta-1})$. Thus the usual order of growth, jump upper bound and gluing bonus alone do not force the new test at a particular least failure. No claim is made that either integer control is a Ramsey sequence. [Finite checks](scale_payments.py) exercise the tail certificate, the common charge, the assignment and both arithmetic controls. The results are paper proofs.
