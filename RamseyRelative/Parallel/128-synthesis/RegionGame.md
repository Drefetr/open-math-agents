# One deletion and many sparse contact regions by minimax

A point can serve different sites under different eligibility rules. Here the rules come from a **weighted test on arbitrary traces**. Each test may choose a different sparse induced subgraph. We convert all those choices into one cap-preserving graph. Missing an entire trace at some sites is allowed, paid by a single physical deletion. No decomposition into shores, coordinates or disjoint blocks is assumed.

## 1. The weighted test

Let $H$ be four-clique-free at safe cap $c$. Safe means containing no triangle and no edge without a supporting tip. Let $\mathcal A$ be a nonempty finite list of $u$-sets on $R\subseteq V(H)$. Write
$$
 L=\log(2u|\mathcal A|)=o(u).
$$
Suppose each safe selection $T$ of deficit $d=c-|T|<u/2$ satisfies
$$
                     |A-T|\le d+h\quad\text{for some }A\in\mathcal A,
                     \qquad 0\le h\le L.                                  \tag{1}
$$
Maximal selections suffice by extending $T$. All logarithms are natural.

Fix $0<\rho<1$. There are constants $\eta,\beta>0$ depending only on $\rho$. Put $m=\lfloor\eta u^2/L\rfloor$ and take any positive integer $k$. A region $X\subseteq R$ is allowed if $\Delta(H[X])\le\beta u/L$. For any probability law $\pi$ on the list put
$$
 b_k(\pi)=\max_{Y\subseteq R,\ |Y|\le k}\mathbb E_\pi |A\cap Y|,
 \qquad
 e(\pi)=\min_{X\ \mathrm{allowed}}\Pr_\pi(|A\cap X|<\rho u).
$$
The first quantity is the sum of the $k$ highest point marginals, padding by zeros. A sufficient condition is
$$
                  b_k(\pi)\ \ge\ 4m\, e(\pi)+64L
                       \qquad\text{for every }\pi.                         \tag{2}
$$
**Conclusion.** For all sufficiently large $u$ delete at most $2k$ points of $R$ and add $m$ triangle-free sites with bare contacts only to surviving points of $R$, keeping cap $c$. One can take $k=\lfloor m/4\rfloor$ for a net gain of at least $m/2$. The price is a count of distinct vertices even when the same deletion pays for many traces.

### Rounding both choices

Use the finite game with columns $A$ and rows $(Y,X)$ as in the two optimizations. The payoff is
$$
           |Y\cap A|-4m\,\mathbf1_{\{|X\cap A|<\rho u\}}.
$$
The best row against $\pi$ has value $b_k(\pi)-4m e(\pi)$ because the two choices are independent. Finite minimax gives a law on rows of expected payoff at least $64L$ in every column. Write $x_z$ for its deletion marginals and $p_A$ for its miss probabilities. Thus
$$
          \sum_z x_z\le k,\qquad x(A)\ge4m p_A+64L.
$$
Delete points independently with probabilities $x_z$, obtaining $Y_*$. Independently choose one region from the region marginal for each of the $m$ sites. Write $B_A$ for the number of sites missing $A$ by the displayed test and $D_A=|A\cap Y_*|$. Then
$$
 \Pr(D_A<B_A+h)
 \le \mathbb E\exp(B_A+h-D_A)
 \le \exp((e-1)mp_A+h-(1-e^{-1})x(A))\le e^{-39L}.
$$
Here $e$ in the exponential estimate is Euler's number. The union bound and $\Pr(|Y_*|>2k)\le1/2$ give one outcome with every $D_A\ge B_A+h$ at cost at most $2k$. This step uses no assertion that missed sites for different traces can be separated.

## 2. Turning the regions into bare contacts

We give the details for the varying allowed graphs. In particular the union of all the regions can have arbitrarily high degree. Use [NeighbourhoodCodes §1](NeighbourhoodCodes.md#1-a-triangle-free-graph-with-expanding-small-sets) with $r=\lfloor\epsilon u/L\rfloor$ and $\lfloor\delta u/(r\log r)\rfloor$ disjoint copies. Choose $\delta$ small then $\epsilon$ smaller, so rounding down loses at most half. The site count is $\Theta(ur)$, so keep any $m$ sites for small enough $\eta$. Independence is at most $K\delta u$ for an absolute $K$.

Each surviving point proposes the neighbourhood of an independent uniform centre in each full copy, with choices independent over copies and points. Restrict to kept sites. Any particular site receives a proposal with probability at most $K_1/r$, and any $1\le j\le r$ sites receive at least one with probability at least $\kappa j/r$ from a given point. This follows by multiplying the miss probabilities over copies. Fix an order of the old points. At site $v$ use only proposals from its chosen region $X_v$ and retain one exactly when no earlier neighbour **in that region** proposed there. Each final row is independent, and each old point sees an independent set of sites. No new triangle is created and all added edges are bare.

Take the incidence of a trace $A$ and a site where $|A\cap X_v|\ge\rho u$. We only need traces with $D_A<\rho u/2$. At least $\rho u/2$ points are eligible at this site after deletion. With $b=\max(1,\beta u/L)$ the number blocked by earlier proposals is bounded above by the sum of independent proposal indicators weighted by counts of later eligible neighbours. The weights are at most $b$ and sum to at most $ub$. Thus the probability of more than $\rho u/4$ blocked points is at most
$$
                  \exp((e-1)K_1u/r-\rho u/(4b)).
$$
Indeed take the exponential moment after division by $b$ and use the chord bound on $[0,1]$. Charge overload once per incidence.

Fix $j\le r$ good sites for $A$, meaning they meet the region threshold, with $j>0$. Without overload at least $\rho uj/4$ eligible incidences are unblocked when their points propose. At least $\rho u/8$ points therefore have at least $\rho j/8$ available sites. This test is known before each point's own proposals. On the first $\lfloor\rho u/8\rfloor$ qualifying trials the conditional chance of a hit is at least $\kappa\rho j/(8r)$. Pad with fresh coins of that probability if necessary. Successive uniform coupling and the binomial lower tail give a constant $\lambda>0$ depending only on $\rho,\kappa$ such that fewer than $\lambda uj/r$ distinct hits **and** no overload has probability at most $\exp(-\lambda uj/r)$. No padding occurs on that joint event.

Choose $K\delta<\min(\lambda,\rho/4)$. Sum the last bound against $|\mathcal A|m^j$ over $j$ and the overload bound against $|\mathcal A|m$. The sum is below one by choosing $\epsilon$ sufficiently small and then $\beta$ sufficiently small since $\log m\le2L$ and $u/r\ge L/\epsilon$. In one assignment every independent group of good sites has at least its size in distinct trace hits. Up to $r$ this follows directly. Above $r$, just $r$ sites hit at least $\lambda u$ points.

Any intrinsically safe exterior $T$ after deletion was safe in $H$. Deficits at least $u/2$ pay automatically. Otherwise take $A$ from (1). If $D_A\ge\rho u/2$, then $d\ge D_A-h\ge K\delta u$ for large $u$. For smaller $D_A$, an accompanying independent site selection of size $j$ forces at least $j-B_A$ hits outside $T$, disjoint from all deletions. Hence
$$
                    d+h\ge |A-T|\ge D_A+j-B_A\ge j+h .
$$
This proves the test.

## 3. One adversarial law at Ramsey order

At the least failing cap $C$, take maximum order $N=L(C)>M(C)$ then minimum marks. Here $L(C)$ denotes the extremal order, distinct from the logarithm $L$. On this graph take $c=C$, $k=\lfloor m/4\rfloor$ and any trace system satisfying (1). Failure of (2) is necessary. This also holds for a host of cap $c\le C$, order $N-p_0$ and fewer marks whenever $m-2k>p_0-1$ at $c=C$, or $m-2k>M(c)-N+p_0$ at smaller cap. This is the direct order comparison after the common deletion.

There is a useful regime where the additive term can be removed from the obstruction. Assume $u\le C$, $L\le u^{1-\xi}$ for fixed $0<\xi<1$, and for a fixed constant $K_3$
$$
               C L\log\log u\le K_3 u^2\log u .                          \tag{4}
$$
For polynomially many traces this includes $u=\Omega(\sqrt{C\log\log C})$. By reducing $\beta$ depending on $K_3,\xi,\rho$, **one law $\pi$ on the given traces satisfies simultaneously for every allowed $X$**
$$
       \Pr_\pi(|A\cap X|<\rho u)\ge
            \max\{b_k(\pi)/(8m),\, 16L/m\}.                              \tag{5}
$$

To see this every allowed $X$ has size at most $\rho ku/(256L)$. This is automatic below $C^{1+\xi/4}$ since (4) gives $C^{1+\xi/4}=o(u^3/L^2)$ by the bound on $L$. Above that cutoff [MixedConflicts §1](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover) with all induced edges as cover gives
$$
          |X|=O_\xi\left(\frac{\beta C u\log\log C}{L\log C}\right).
$$
Use (4), $u\le C\le u^{2+o(1)}$ and $\eta$ fixed before $\beta$. Now take a law violating (2). If $e(\pi)\ge1/2$ then (5) holds since $b_k\le u=o(m)$ and $L=o(m)$. Otherwise the best $X$ carries expected intersection at least $\rho u/2$. Its top $k$ marginals give $b_k\ge(\rho u/2)\min(1,k/|X|)\ge128L$. Inserting this into the strict violation gives (5).

**Consequence for all partitions at once.** Take $0<\rho<p\le1$. Partition $R$ arbitrarily, with cross-part degree at most $\beta u/L$, such that each part admits a random independent set with point probabilities at least $p$. For example a proper colouring with $b$ colours gives $p=1/b$. The partition can be chosen after $\pi$. Put $V(A)=\sum_i |A\cap R_i|^2$ and $\tau$ equal to the right side of (5). Then
$$
 \Pr_\pi\left(V(A)\ge\frac{2(p-\rho)^2u^2}{\log(2/\tau)}\right)
                         \ge \tau/2 .                                    \tag{6}
$$
Indeed take the independent sets independently across parts. Their union is allowed. For fixed $A$ its miss probability is at most $\exp(-2(p-\rho)^2u^2/V(A))$ by the bounded independent sum inequality, using ranges $|A\cap R_i|$. Average (5) and bound this exponential by $\tau/2$ below the threshold and by one otherwise. This permits unbounded internal degrees, arbitrary overlaps and completely different partitions under the **same** witness law. The traces contributing to (6) can change with the partition.

For application one may take a maximal packing of actual maximal selections of deficit below $u/2$ traced on a fixed region, separated by symmetric difference greater than $h$, and choose any $u$ points per packed trace if available. Every safe $T$ under consideration extends to such a maximal selection by adding at most $d$ vertices. This verifies (1) from that packing. One can use $h=0$ without any convention about the list length.

## 4. A nonbinary control with no common successful region

Take $q=\lceil1.5\log u\rceil$ and $u$ blocks. In each block take $q$ disjoint pentagons with independent classes replacing vertices and complete joins replacing edges. Initially use even $u$ and balance the class sizes $w_i$ over coordinates so $2\sum_i w_i=u$, with all five classes in coordinate $i$ of size $w_i$. A trace chooses both full classes of an independent pair in each pentagon of **one** block. There are $u5^q$ traces, $L=\Theta(\log u)$ and $|R|=5u^2/2$. Use these options in the [path switch host](OppositeShoreCodes.md#3-necessity-and-comparison-on-one-host). The same rank calculation applies to any triangle-free labels with independent options of size $u$. Every option is the exact label part of a maximum and (1) holds with $h=0$.

Use $\rho=1/200$. An allowed region for small enough $\beta$ misses at least $(2/5)^q$ of the uniform law. In each coordinate the classes contributing more than $\beta u/L$ points form an independent set, since adjacent classes are joined completely. At least two of the five independent pairs avoid that set. Choosing only such pairs gives intersection at most $2q\beta u/L<\rho u$. In particular even $m$ individually optimized regions must miss some trace at least $m(2/5)^q$ times, growing polynomially.

Conversely choose an independent pair uniformly and independently per coordinate **in every block** and keep those full classes. For any fixed trace, each of its coordinates has positive overlap with probability $3/5$. Each positive overlap contributes at least $u/(3q)$ for large $u$. Thus a miss has probability at most
$$
 \Pr({\rm Bin}(q,3/5)<0.02q)
 \le [e^{0.08}(0.4+0.6e^{-4})]^q\le u^{-1.2}.
$$
The estimate uses the exponential moment at $-4$. Therefore $e(\pi)\le u^{-1.2}$ for every law. With $k=\lceil u^{1.9}\rceil$, the top $k$ point marginals always sum to at least $ku/|R|$, which beats $4m u^{-1.2}+64L$ for large $u$. The theorem gains $\Omega(u^2/\log u)$ net sites.

On this same label interface every independent row misses an option, so no bare site works without deletion. A pure label deletion dropping rank by $d$ costs at least $ud$ by taking a maximum in each block. Also $d\le u$ and $M(d)\le ud$ for large $u$, so a disjoint Ramsey graph cannot give a net gain. This control is below first-failure order. The general obstruction (5) has not been ruled out.

[Checks](region_game.py) exercise the game, rounding inequality, varying eligibility and pentagon control.
