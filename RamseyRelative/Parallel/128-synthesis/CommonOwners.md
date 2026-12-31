# One choice of owners for many exterior selections

[ExteriorProfiles, Section 5](ExteriorProfiles.md#5-a-positive-payment-from-a-large-independent-set) charged every exterior point lacking a bare contact to an independent set $I$. A switch that keeps some marked contacts removes that charge from the single-selection result. A different use of the same switch makes the price simultaneous. **A uniform random half-sample of owners pays against exponentially many prescribed near-maxima**, in the range below. All ranks and blockers in the comparison use the original graph.

## 1. Switching a marked pair

Let $G$ be four-clique-free of safe cap $C$, so safe sets avoid all original bare edges and triangles. Every neighbourhood is safe, hence degrees are at most $C$. Fix an independent $I$ of size $C-a$ and a disjoint safe $T$ of size $C-b$. Take any $N>0$ outside vertices and write
$$
                     L=\frac{N^2}{(C+1)N+2C^3}.
$$
For $X\subseteq I$ write $c_T(X)$ for the minimum number of omissions from $T$ admitting $X$. Its blockers are bare singletons and pairs completing a triangle with an owner in $X$. Define the net margin
$$
                        P_T(X)=c_T(X)-|X|-a-b.
$$

Suppose $m$ disjoint adjacent pairs $(i,t)$ across $I,T$ admit every choice of one point per pair as an originally safe set. **Then $C-m\ge L$ even if the pair edges are marked.** On the $N$ candidates keep the induced graph. For each pair add all edges between the bare neighbours of $i$ and all neighbours of $t$ there. These two lists are disjoint since a common neighbour would mark its contact to $i$. An independent set $Y$ in the auxiliary graph can take $t$ if $Y$ sees $i$ by a bare edge and $i$ otherwise. Every chosen $t$ is anticomplete to $Y$. The other representatives belong to the independent set $I$, so no triangle with $Y$ is possible and no bare contact remains. Thus the auxiliary independence number is at most $C-m$. Its edge count is at most $NC/2+mC^2$, proving the bound by random ordering. Requiring *both* representatives to be anticomplete to $Y$ would lose this argument.

### A payment without the $M(a)$ charge

Greedily take a new owner in $I$ with two disjoint blockers on remaining $T$, removing the owner and all points of the two blockers. Let $q$ be the number taken and $X$ their set. At termination every remaining nonempty blocker family at one owner has a common point. A singleton forces that point; pairwise intersecting pairs without a common point form a triangle, excluded inside $T$. Choose one centre per nonempty family. All remaining owners can join the remaining $T$ minus the distinct centres. Consequently there are at least $C-a-b-5q$ distinct centres. Keep one owner per centre. These pairs admit every representative choice since a selected owner omits its centre and the owners are independent. The switch gives
$$
        5q\ge L-a-b,\qquad
        \boxed{\displaystyle P_T(X)\ge q-a-b\ge (L-6a-6b)/5.}       \tag{1}
$$
The first inequality for the margin uses $2q$ disjoint blockers. The same allocation pays at least $|X'|-a-b$ on every subset $X'\subseteq X$.

At the least failing cap $n>M(C)$, with $M$ the triangle-free Ramsey order function, the whole exterior gives $L=\Omega(C/\log^2 C)$ by [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex). Thus $a+b=o(C/\log^2 C)$ suffices, uniformly in the choice of $T$ but with $X$ allowed to depend on it. An intrinsic maximum after removing $I$ has $b=O(\sqrt{C\log C})$ by smaller-cap comparison. In particular failure of all positive payments now requires $C-\alpha(G)=\Omega(C/\log^2 C)$.

## 2. A finite probability bound

Take $X$ by independent fair bits on $I$. Let $r\ge1$ be an integer with $a+r\le C$, $0<\epsilon\le1/16$, and put
$$
 u=M(a+r),\qquad
 B=\frac{(L-a-r-b-u)_+}{32}
       -\frac{b+u}{2}-2\epsilon C-r-a-b .
$$
Then
$$
             \boxed{\Pr(P_T(X)< B)\le (1+\epsilon)^{-r/3}.}        \tag{2}
$$

**Finding nearly uniform bits.** Suppose the bad event has larger probability. On the remaining cube use the uniform distribution conditional on that event. Whenever a pattern on $j$ free coordinates, $1\le j\le3$, has probability above $(1+\epsilon)2^{-j}$, fix it. This increases the density of the bad event in the restricted cube by a factor greater than $1+\epsilon$. Fewer than $r/3$ steps can occur since density is at most one. Call the free owners $J$. At termination every pattern on at most three distinct free owners has probability at least $2^{-j}-\epsilon$ by summing the other pattern bounds. All subsequent expectations use this one conditional distribution. In particular
$$
                   \mathbb E|X|\le C/2+\epsilon C+r.               \tag{3}
$$

**Baseline and additional blockers.** At most $u$ points of $T$ have no original bare neighbour in $J$. Indeed they induce a triangle-free graph, and every independent subset can join $J$, which has size at least $C-a-r$. On the rest $T_0$ assign each point $t$ one arbitrary bare owner $i(t)\in J$. Whenever $i(t)\in X$, omission of $t$ is compulsory.

Greedily reserve pairwise disjoint additional blockers in $T_0$. Each consists of

* a point with a bare owner $i\in J$ different from its assigned owner, or
* a pair completing a triangle with an owner $i\in J$.

Record that $i$ with the blocker. Repetitions of owners are allowed. In the second case neither endpoint can be assigned to $i$ since both contacts are marked. After $w$ reservations at termination, the remaining points have only their assigned bare contacts to $J$ and no triangle with a point of $J$. Let $m$ be the number of distinct remaining assigned owners. All remaining points can join $J$ minus these $m$ owners, so
$$
                      m\ge C-a-r-b-u-2w .
$$
Keeping one point per such owner gives free pairs as in Section 1. Thus $2w\ge L-a-r-b-u$.

For each reserved blocker, the event that its recorded owner is selected and its assigned owners are absent has probability at least $1/8-\epsilon\ge1/16$. It prescribes at most three free bits, consistently even when the assigned owners coincide. On that event the blocker forces an omission beyond the baseline. These extra charges add by disjointness of the reserved points, without independence of the events. Hence
$$
           \mathbb E c_T(X)\ge (1/2-\epsilon)(C-b-u)+w/16 .
$$
Together with (3) this gives $\mathbb E P_T(X)\ge B$, contradicting the conditional support. This proves (2).

## 3. A common comparison and its limit

At the least failing cap there are positive absolute constants $\eta,\gamma,\lambda$ such that for all sufficiently large $C$, if
$$
        a\le\eta\sqrt{C/\log C},\qquad b\le\eta C/\log^2 C,
$$
then
$$
 \Pr\left(P_T(X)<\gamma C/\log^2 C\right)
             \le \exp\left(-\lambda\sqrt C/\log^{5/2} C\right).     \tag{4}
$$
Use $r=\lfloor\eta\sqrt{C/\log C}\rfloor$, $\epsilon=\eta/\log^2 C$ and the whole exterior. Now $M(a+r)=O(\eta^2 C/\log^2 C)$ for fixed $\eta$ and large $C$. Choose $\eta$ small against the uniform lower bound for $L$.

Take any prescribed family of at most $\exp(\lambda\sqrt C/(2\log^{5/2} C))$ such exterior selections. The union bound gives a **single** $X$ beating every comparison by $\gamma C/\log^2 C$. It may be required to have size between $|I|/3$ and $2|I|/3$ by elementary binomial concentration. The selections may overlap arbitrarily. The conclusion also tolerates nearby traces. For any originally safe $R$ outside $I$,
$$
                 P_R(X)\ge P_T(X)-2|T-R|.                         \tag{5}
$$
Indeed extending a cover on $R$ by $T-R$ pays for $T$, and the deficit increases by at most $|T-R|$. In particular a cover by that many one-sided balls of radius $\gamma C/(4\log^2 C)$ preserves half the margin.

Equivalently, for any such $R$ a safe subset of $R$ accompanying this common $X$ must omit at least $|X|+a+(C-|R|)+\gamma C/(2\log^2 C)$ points. A family offering a cheap response to **every** middle-sized $X$ must therefore escape the stated covering bound. The probability estimate concerns the *total* price over the sampled owners. It does not show that an individual owner blocks every trace, or that all subsets of the common $X$ have large price. Those distinctions prevent using it directly as a [template recovery](TracePayments.md#1-exact-adaptive-recovery). No bound on the covering number of all near-maxima is assumed.

[Finite checks](common_owners.py) test the switches, the conditional cube calculation, repeated additional charges and nearby traces. These are paper proofs.
