# Simultaneous exchanges on the original maximum

The price assumption in [RankLoss](RankLoss.md) can be dropped for separation on polynomially sublinear scales. Every exchange below works on the same actual base after a prescribed deletion. The retained part of the base is exact, even after extending to an inclusion-maximal selection. The same calculation gives a recovery test by copying the exchanged vertices and paying only for critical outsiders.

## 1. Exact exchanges

Use a four-clique-free graph $G$ of safe cap $C$, delete $Y$ of size $k$, and set $H=G-Y$. Recompute forbidden bare edges and triangles in $H$ and keep these witnesses fixed until the final deletion. Fix any inclusion-maximal safe $T$ in $H$ and put $a=C-|T|$. A prescribed safe set $X\subseteq T$ may be protected.

Let $I$ be independent outside $T$, anticomplete to $X$, with the sets $N_H(i)\cap T$ pairwise disjoint for $i\in I$. At $i$ the blockers on $T$ are its selected bare neighbours as singletons and its selected triangle pairs. Choose a minimum transversal $D_i$ of these blockers, of size $m_i\ge1$. For $A\subseteq I$ write $D(A)=\bigcup_{i\in A}D_i$, $m(A)=\sum_{i\in A}m_i$. Then
$$
                  (T-D(A))\cup A
$$
is safe. No conflict can involve two labels, and the chosen transversals meet all remaining conflicts. In **every** safe extension $S_A$,
$$
               S_A\cap T=T-D(A),\qquad S_A\cap I=A.                  \tag{1}
$$
Indeed every removed point has a blocker meeting its own transversal only there, by minimality. All other points of that blocker stay present by disjointness. An unused label retains its entire neighbourhood on the base and thus a blocker. This proves (1), including for arbitrary maximal extensions. In particular these contain $X$, have deficit at most $a+m(A)-|A|$, and
$$
            |(S_A\triangle S_B)\cap T|=m(A\triangle B).              \tag{2}
$$

## 2. A large family with separation at every sublinear scale

Suppose $n=|G|\ge M(C)$, $k=o(n)$, $|X|=o(C/\log C)$. Take any candidate region of at least $\eta n$ vertices for fixed $\eta>0$. There is **one** choice of $I$ there and an integer $1\le m\le K_\eta\log C$ such that
$$
            m\le m_i<2m,\qquad |I|\ge c_\eta C/(\log C)^3.           \tag{3}
$$
To see this, remove $Y,T,N_H(X)$ (using $N_H(X)$ only in the remainder). Neighbourhoods are safe, so degrees are at most $C$. The removed order is $o(n)$ by [Ramsey growth](https://arxiv.org/abs/1302.6279). Total incidence with $T$ is at most $C^2$. Hence a positive fraction of the graph remains with at most $K_\eta\log C$ contacts on $T$. Group their transversal sizes in dyadic intervals. A largest group has order $\Omega_\eta(n/\log\log C)$. Choosing one label rules out at most $1+C+K_\eta C\log C$ candidates including itself, its neighbours and all sharers of its top contacts. Greedy selection proves (3).

Fix $0<\delta<1$. For all sufficiently large $C$ and **every**
$$
            8K_\eta\log C\le j\le C^{1-\delta}
$$
there are $\exp(\Omega_{\eta,\delta}(j))$ maximal safe selections in $H$ containing $X$, of deficit at most $a+j$, with pairwise differences on $T$ alone of size at least $j/8$.

Indeed take $r=\lfloor j/(2m)\rfloor$, so $mr\ge j/4$. Of the $r$-subsets of $I$ one can retain at least $2^{-r}(|I|/r)^{r/2}$ with pairwise intersections less than $r/2$. For a fixed subset the fraction intersecting it in at least $r/2$ is at most $2^r(r/|I|)^{r/2}$ by a union bound on prescribed subcollections. Apply greedy packing. Now $\log(|I|/r)\ge(\delta/2)\log C$ eventually, and (1)-(2) give the claim, even with $j/4$ separation.

**Original cap.** At the least failing cap with $n=L(C)$, take $T$ largest in $H$ through $X$. By the [conditional return](RankLoss.md#2-conditional-selections-and-a-deletion-test), deleting $Y,X$ and all outside neighbours of $X$ leaves rank at most $C-a-|X|$. Thus
$$
 M(a+|X|)\le k+(C+1)|X|,                                               \tag{4}
$$
using smaller-cap comparison and disjoint union when $a+|X|>0$. With no prescription, $a=O(\sqrt{k\log(2k)})$ (zero for $k=0$). In particular for growing $k=O(\sqrt{C\log C})$ and $k\ge 8K_\eta\log C$, taking $j=k$ gives exponential separation within deficit $k+o(k)$ **in the actual remainder**. For a single prescribed point the sharper individual limit (1) of RankLoss applies. The term $a$ is essential to the scope of the result. No assertion is made that all these maximal selections have maximum size.

**Residual choice.** Take the candidate region to be the vertices of either $J$ from [TwoScales](TwoScales.md). It has positive density by its edge count. We can even choose $J$ inside the remainder. Each label can reserve $\Omega(C)$ distinct neighbours in $J$ outside $T\cup I$, disjoint across labels. Indeed take the greedy list only up to the lower bound in (3). Previously reserved points have order $O(C^2/\log^3 C)=o(n/\log\log C)$. At most a constant times that many candidates have lost half their $\beta C$ neighbours to reservations, by the maximum degree bound. Skip those candidates and reserve $\lfloor\beta C/4\rfloor$ unused neighbours per choice, excluding $T$ and future labels from the reservations by skipping reserved candidates. The contacts are originally bare or have the internal triangle multiplicity of $J$. The optional [link splitting bound](LinkSplitting.md) also gives $m=\Omega_\eta(\log C/\log\log C)$ for $a=o(C)$ by discarding a sufficiently small fixed fraction **before** grouping. Original blockers on $T$ remain blockers in $H$. Only these optional refinements use the four-clique-free independence preprint.

## 3. Paying for the outside entrants

Use any subfamily $I$ from Section 1, with all other outsiders treated as ordinary vertices. Replace each $i$ by an independent class of size $m_i$ on its full old neighbourhood. The order gain relative to $H$ is $w=m(I)-|I|$. The [projection formula](ExpandingTriples.md#1-the-finite-recovery-test) applies. On $T\cup I$ the rank stays exactly $|T|$ because $m(A)$ is precisely the minimum loss on $T$ for inserting $A$. Only outside entrants can undo this balance.

For $A\subseteq I$ and $E\subseteq V(H)-(T\cup I)$ with $A\cup E$ safe, let $q(A,E)$ be the minimum number of base points omitted to keep $A\cup E$ safe with the rest of $T$. Equivalently hit the nonempty projections on $T$ of forbidden cliques in $T\cup A\cup E$. Define
$$
 f(A,E)=|E|+m(A)-q(A,E)-a .
$$
A positive pair is exactly a possible cap violation with these outside points and labels. Neither side can be empty. Keep the inclusion-minimal positive pairs, ordered by simultaneous containment. If a common set $Z$ of ordinary outsiders meets their $E$ sides and
$$
                         k+|Z|<w,                                   \tag{5}
$$
the expanded graph minus $Z$ gains order at cap $C$. Indeed induced deletion cannot create a new safe selection. Thus in a maximum-order graph the transversal number of the $E$ sides is at least $w-k$ for every chosen subfamily. This charges a physical deletion once, even if the point supports several rows.

There are extra restrictions on the **same** minimal pair. For each $y\in E$,
$$
 f(A,E)=1,\qquad q(A,E-y)=q(A,E).
$$
Removing $y$ lowers the first positive term by one and cannot increase $q$. Minimality gives both equalities. For every nonempty $B\subseteq A$,
$$
                 q(A,E)-q(A-B,E)\le m(B)-1.                         \tag{6}
$$
This follows by subtracting the nonpositive score after removing $B$. In particular each participating label has to save at least one unit of its isolated cost.

**Simultaneous contacts.** Fix any one optimal omission set $D$ for the full pair. For each $i\in A$ write $R_i=D\cap N_H(i)$. These sets are disjoint and have sizes at least $m_i$. Restoring all $R_i$ after removing $i$ would contradict (6) for $B=\{i\}$. Therefore a forbidden clique in $T\cup(A-i)\cup E$ meets $D$ in a nonempty subset of $R_i$. It must use $E$ since $T$ is safe and other labels have no neighbour in $R_i$. These cliques are distinct across all participating labels, even though an entrant can serve more than one. This is a test on actual cliques for one common optimum. Cross triangles involving the removed label itself cannot provide that certificate.

For example take $H$ a star on $m\ge2$ leaves with centre $i$ and add one more vertex $y$ adjacent just to one leaf. Take $T$ to be the leaves, $C=m$, $I=\{i\}$. The unique minimal positive pair is $(\{i\},\{y\})$, and its paid contact is the pendant edge at $y$. Deleting $y$ permits $m-1$ extra copies, a net gain for $m\ge3$. This illustrates the payment below Ramsey order.

The separation statement now holds without knowing the original Ramsey slope. The unresolved issue is obtaining (5) in a first failure. Separated maximal extensions by themselves give no upper bound on this simultaneous transversal. [Checks](exchange_families.py) test the exact exchanges, weighted cap, minimality and restoration certificates.
