# Sampling deletion patterns and multiplying exchange costs

**Main result.** Fix a positive fraction $\epsilon$ and a positive integer $h$. In a four-clique-free graph of safe rank $C$ and order $n\ge M(C)=R(3,C+1)-1$, prescribe **any** $h$ maximum safe sets. Every region of size at least $\epsilon n$ contains an independent family $I$ outside their union with
$$
 |I|=\Omega_{\epsilon,h}(C\log\log C/\log C).
$$
For each prescribed maximum $T$ and **every** $B\subseteq I$,
$$
 \boxed{\quad (T-X)\cup B\text{ safe},\quad X\subseteq T
       \quad\Longrightarrow\quad |X|\ge k|B|,
       \qquad k=\Omega_{\epsilon,h}(\log\log C).\quad} \tag{1}
$$
For each $T$ there are $k$ actual blockers per label, disjoint across all labels and within each label on that maximum. Safety refers throughout to original bare edges and triangles. The constants and sufficiently large cap threshold may depend on the displayed fixed parameters. The sampling bound below is finite.

This replaces the additive surplus in [StrictRequests](StrictRequests.md) by a growing factor. Unlike [PatternCrowding](PatternCrowding.md), the bound on easy entrants does not restrict how many different patterns are used.

## 1. Point sampling with the exact overlap correction

Let $S$ be safe of size $C-a$. Suppose each $y$ in a nonempty set $Y$ outside $S$ has a pattern $P_y\subseteq S$ of at most $b$ deletions permitting entry. Require all points to be neighbours of $y$, of which at most $m$ in the pattern are marked neighbours. One can always discard non-neighbours. Write $N=|Y|$.

For an integer $r\ge2$ and real $L>0$, put into $Q$ each point occurring as a **marked** neighbour in more than $L$ patterns. Thus $|Q|\le mN/L$. Set $A_y=P_y-Q$. Write $\rho=r^{1-b}$ for $b\ge1$. For the decreasing convex function $f(d)=c\log(d+2)/(d+1)$ of [Davies et al., Corollary 1.6](https://arxiv.org/pdf/2611.04297#page=5), we have
$$
 \rho N f\left(\frac{\rho}{r}\left[C+mL(r^m-1)\right]\right)
 \ \le\ |S-Q|+r(a+|Q|). \tag{2}
$$
We use the same preprint input as in [TriangleCores](TriangleCores.md), namely that a four-clique-free graph of average degree $d$ has independence number at least its order times $f(d)$.

Pad every $A_y$ to size $b$ with private dummy points. Colour $S-Q$ and all dummies independently uniformly with $r$ colours. Put $y$ in bin $i$ if its entire padded pattern has colour $i$. Each label survives with probability $\rho$. In each bin we may insert any independent subset after deleting $Q$ and that colour of real points. Indeed every individual entry is permitted and no conflict uses two independent labels. Summing the independence numbers gives the right side of (2) as an upper bound for every outcome.

For adjacent $x,y$ the probability of sharing a bin is exactly
$$
                  (\rho^2/r) r^{|A_x\cap A_y|}.
$$
Every common point forms a triangle with $x,y$, so only marked entries contribute. Each label has at most $mL$ adjacent partners with any overlap. The maximum degree is at most $C$ by neighbourhood safety. Thus twice the expected total within-bin edge count is at most
$$
           N(\rho^2/r)\left[C+mL(r^m-1)\right].
$$
Use Jensen over all outcomes and bins, weighted by bin size times outcome probability and normalized by $\rho N$. This gives (2) without any concentration assumption.

## 2. A bare or triangle alternative in one prescribed maximum

For every fixed $\eta>0$ there exist positive constants $\xi,\lambda$ such that whenever $a\le\xi C$, fewer than $\eta n$ outsiders have a pattern with both
$$
              b\le\lambda\log C,\qquad m\le\lambda\log\log C. \tag{3}
$$
Here the bounds refer to pattern size and number of marked entries. To see this, suppose $N\ge\eta n$. We have $n=\Theta(C^2/\log C)$ by the [Ramsey lower bound](https://arxiv.org/abs/1302.6279) and $nf(C)\le C$. Take $r$ a sufficiently large constant depending on $\eta$, $L=C/\sqrt{\log C}$ and $\lambda=1/(4\log r)$. Use integer floors for the bounds. Then
$$
 |Q|=o(C),\qquad mLr^m=o(C),\qquad \rho/r\ge C^{-1/4}.
$$
The left side of (2) is at least $c_0 r N\log C/C$ for an absolute $c_0>0$, by evaluating $f$ at $2\rho C/r$. Choose $r$ so this exceeds $3C$ and take $\xi=1/(2r)$. The right side is at most $(3/2+o(1))C$, a contradiction.

A blocker for $y$ in $S$ is a bare neighbour singleton or a pair forming a triangle with $y$. Take the bare neighbours and both endpoints of any maximal matching of triangle blockers. These points hit every blocker. Consequently, except for fewer than $\eta n$ outsiders, either there are at least $(\lambda/2)\log C$ bare neighbours or every maximal matching of triangle blockers has at least $(\lambda/2)\log\log C$ edges, for large $C$. The two types may coexist. The exceptional set can depend on $S$.

## 3. From individual contacts to simultaneous multiplication

Set $\eta=\epsilon/(4h)$ and use the preceding constants. Choose $k=\lfloor(\lambda/3)\log\log C\rfloor$ and $D=\lceil 2kn/(\xi C)\rceil$. On each prescribed maximum $T$ separately, process all outsiders in any order. Greedily pack disjoint blockers for the current label avoiding points of load $D$, stopping at $k$. On success keep them and charge every point used. On failure discard this attempt.

The final saturated set $Z$ has size at most $2kn/D\le\xi C$. For a failed label, the union of its attempted blockers meets every blocker remaining in $T-Z$, since the unsaturated set only shrinks. Intersect that union with $T-Z$. It gives an entry pattern of size at most $2(k-1)$ there, meeting both bounds (3). This argument allows points from a failed attempt to become saturated later. Thus fewer than $\eta n$ fail on each maximum. After discarding failures and the maxima, at least $\epsilon n/2$ labels remain in the given region for large $C$.

On these $N'$ labels draw an auxiliary edge if their kept certificates intersect on any one prescribed maximum. Its maximum degree is at most $d=2hkD$. We need independence in this graph and in $G$ simultaneously. The union need not be four-clique-free.

Sample labels independently with probability $p=1/(4d)$. Let $V_0$ be the sample and $e_1,e_2$ its edge counts in the auxiliary graph and $G$ respectively. Then
$$
 \mathbb E\left[|V_0|-e_1-\frac{e_2}{4pC}\right]\ge 3pN'/4.
$$
Fix such an outcome and remove at most one point per auxiliary edge to cover them all. The remaining set has size at least $3pN'/4$ and original average degree at most $8pC$. Apply $f$ to the original induced graph there. Since $pC=\Theta_{\epsilon,h}(\log C/(\log\log C)^2)$, the resulting independent family has size $\Omega_{\epsilon,h}(N'\log\log C/C)$ as claimed. Every successful insertion must hit every one of the disjoint kept blockers, proving (1).

## 4. What the erasure witnesses must supply

At [maximum order with both edge tie-breaks](DistanceRecovery.md), one may prescribe maxima obtained from earlier erasures. For each $x\in I$, each neighbour $y$ and **every** safe $(C+1)$-set $W$ after erasing $xy$, put $U=W-\{y\}$. This is an original maximum through $x$. Apply (1) to $B=U\cap I$ and $X=T-U$ since $(T-X)\cup B\subseteq U$. It gives
$$
             |U-(T\cup I)|\ge(k-1)|U\cap I|
$$
simultaneously for each prescribed $T$. The extra entrants may differ across maxima. This forces many additional entrants even when only one chosen label occurs. The bound still permits a maximum to supply all these entrants. It does not establish enlargement or strict descent.

[Exact finite checks](pattern_sampling.py) integrate out the dummy colours and check the bin inequalities, overlap probabilities, saturation covers and exchange bills. The asymptotic conclusions are paper proofs using the independence estimate above.
