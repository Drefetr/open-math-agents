# Splitting matched pairs while blocking a common comparison set

The pair charge in [ExteriorFans](ExteriorFans.md) vanishes on one endpoint per pair. Other triangles in the **same selection** can defeat this escape. We construct a matching, both complementary choices of endpoints and a single comparison set together. Even small parts of either choice force every comparison point out. A small proportion of owners are left free. The choice of orientations matters.

## 1. Statement

Let $G$ be four-clique-free at the least failing safe cap $C$, with $n>M(C)$ as in ExteriorFans. Fix **any** safe maximum $S$. Write $l=\log C$ and $k=\lfloor c l/\log l\rfloor$ for a sufficiently small absolute constant $c>0$. Fix positive $\gamma,\beta$ with $\gamma+2\beta<1$, and put $p=l^{-\gamma}$ and $b=\lfloor l^\beta\rfloor$.

For sufficiently large $C$ there exist an originally safe $T$ outside $S$, of deficit $O(C/l^4)$, and a partition of $S$ into $2b$ classes $A_j^+,A_j^-$, each of size $(1+o(1))C/(2b)$, with these properties.

* All but $O(pC)$ owners are grouped into singletons and pairs. Each singleton has an original bare contact or a pair making a triangle with it in $T$. Each pair is an edge of $G[S]$ with a tip in $T$. The assigned witnesses use any point of $T$ at most $\lceil l^6\rceil$ times. The two endpoints of each pair lie in opposite signs of the **same** index $j$.
* For **every** $t\in T$ and **every** class there are $\Omega(pk/b^2)$ disjoint blockers for $t$ within that class. A blocker is a bare neighbour or both other vertices of an original triangle. In particular, if a safe set contains a full class it misses **all** of $T$. This still holds if fewer than the guaranteed number of points are removed from that class.

Thus when there are only pair units, each sign chooses exactly one endpoint per matched edge, supplemented by its share of the free owners. Each of its $b$ classes alone costs $|T|$ omissions, a factor asymptotic to $2b$ over the class size. This is a lower bound on actual omissions before adding any further entrants.

**Pure pair case.** Suppose on $L\subseteq S$ each owner has an exterior cover as in [ExteriorFans, Section 1](ExteriorFans.md#1-a-finite-sampling-test), with a common veto $Y$. If
$$
 |S-L|=O(C^{1-\epsilon}),\qquad |Y|+\sum_{i\in L}|Q_i|=O(C^{2-\epsilon})
$$
for any fixed $\epsilon>0$, we can require all units to be pairs and every displayed blocker to be a triangle pair in $L$. This applies to the stalled construction of [Section 3 there](ExteriorFans.md#3-application-to-a-prescribed-maximum) starting at $W=S$ since its strict exponent inequalities give polynomial slack.

## 2. Getting enough blockers at the necessary precision

We record the quantitative change to the [AssignedBases blocker lemma](AssignedBases.md#4-a-lower-bound-against-every-preselected-family). On the exact $S$ there are $O(C^2/l^{12})$ outsiders with fewer than $k$ disjoint blockers. Here and below disjointness is within a list.

Indeed in that proof take $r'=\lceil l^{12}\rceil$, $s'=\lceil l^{24}\rceil$. The maximum weight $(2r's')^{2k}$ is still at most $C^{1/4}$ for small enough $c$. For $N$ exceptional outsiders the expected ordered edge weight is $O(CN)$ since the extra term is at most $4CkN/\sqrt{s'}$. Expected deletions are at most $C/r'+2kN/(C\sqrt{s'})=O(C/l^{12})$ using $n=O(C^2/l)$ by [the closed neighbourhood bound](RankLoss.md#1-the-price-through-a-vertex). There is no initial deficit. With $\theta=C^{-1/4}$ the same mixed-conflict and Cauchy–Schwarz step gives, if $\theta N\ge2C^{3/2}$,
$$
 O(\theta^2 CN)\ \ge\ \Omega\left(
 \frac{(l/\log l)\theta^2 N^2}{C/l^{12}+\sqrt C}\right).
$$
Otherwise $N<2C^{7/4}$. Both give the stated bound.

Delete $S$ and those exceptions. In the pure pair case also delete $Y$, all covers and all outsiders seeing $S-L$ (at most $C|S-L|$ by neighbourhood safety). Then no one-owner conflict with an owner of $S$ and the surviving exterior remains. Disjoint union and [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex) give $n-M(C-d)>M(d)$ larger than the entire bill for $d=\lceil C/l^5\rceil$. Smaller-cap comparison gives an intrinsic safe $T_0$ of size $C-d$ in the remainder. It stays safe in $G$. Fix any $k$ disjoint blockers on $S$ for each point of $T_0$.

## 3. A maximal allocation and a random release

Greedily allocate the units in Section 1 on unused owners with witnesses in $T_0$, stopping when no unit can be added within the load limit $K=\lceil l^6\rceil$. Saturated points $Z$ number at most $2C/K$. Every remaining owner can return **simultaneously** to $T_0-Z$, since any conflict across the two safe shores would supply a further unit. Hence at most $d+2C/K$ owners remain free.

Independently for each pair, release it with probability $p$. An unreleased pair receives a uniform index and a fair orientation into the corresponding opposite classes. Released endpoints, singletons and free owners receive independent uniform classes. All decisions are independent between initial units.

Fix $t$ and a class. Among its $k$ disjoint blockers retain at least $k/3$ using mutually disjoint initial units, counting each free owner as its own unit. Indeed a blocker meets at most two others through the mates of its members. Each retained blocker lands wholly in this class with probability at least $p/(4b^2)$. Even a blocker equal to an initial pair gets this probability by release. These events are independent on the retained list. Thus the probability of fewer than $pk/(24b^2)$ successes is at most $\exp(-pk/(96b^2))$ by the binomial lower tail.

The expected number of tips bad in any class is at most $2bC\exp(-pk/(96b^2))=o(C/l^{12})$ by $\gamma+2\beta<1$. With probability tending to one there are at most $C/l^{12}$ such tips. Each class has mean size $C/(2b)$ and variance at most $2C$ by independence across units. Chebyshev and a union bound give the size conclusions simultaneously (even with error $C^{2/3}$). At most $2pC$ pairs are released with probability tending to one by the same variance argument.

Take such an outcome. Drop the bad tips to obtain $T$ and free any units whose witness was lost. This costs at most $KC/l^{12}$ units by the load limit. Keep the classes unchanged. The blocker lists for surviving tips remain valid because they are original conflicts and use only $S$. This proves the theorem.

## 4. Robust matching between arbitrary classes

In the pure pair case we can additionally require the following for the **same** partition and $T$. Delete any $Z\subset T$ of size at most $C/l^4$. Between **any two distinct classes**, even of the same sign, there is a matching leaving $O(C/l^{3/4})=o(C/b)$ owners unmatched in their union, each edge supported by a tip in $T-Z$. Thus even the pairing of classes may be chosen afterwards. These alternative matchings need not respect the load bound.

For $D\subseteq T_0$ of size at most $2C/l^4$ let $J_D$ on $S$ have the edges tipped by $T_0-D$. Its independence number is at most $d+|D|$, since an independent set returns to $T_0-D$ by the absence of one-owner conflicts. We show that with high probability the random classes work for all these graphs. This includes the later loss of bad tips.

In the bipartite double cover of $J_D$, consider any rectangle $U,V\subseteq S$ with no edge from $U$ on the left to $V$ on the right. Start with both copies of $S$. While the remaining maximum degree is at least $r=\lceil l^2\rceil$, inspect a highest-degree vertex with fixed tie-breaking. If it belongs to the rectangle's two shores, record it and remove it and all its neighbours. Otherwise remove only it. At most $2C/r$ vertices are recorded. The record as an unordered set determines the entire run, since membership of each inspected point is then known. Adding the recorded points back to the surviving shores gives supersets $P,Q$ of $U,V$ with crossing maximum degree below $r$. Recorded points have no remaining opposite neighbours. Thus $J_D[P\cap Q]$ is $r$-colourable and
$$
                  |P|+|Q|\le C+r(d+|D|).
$$
Over all $D$ and records there are at most $\exp(O(C\log l/l^2))$ such containers, by the binomial sum bounds on sets of size $2C/l^4$ and $2C/r$.

For each fixed shore and class, its count differs from its mean (shore size divided by $2b$) by at most $C/l^{3/4}$ except with probability $2\exp(-\Omega(C/l^{3/2}))$ by Hoeffding on independent unit contributions in $[0,2]$. The union bound holds also for the full classes. Therefore any empty rectangle between two classes has total size at most $C/(2b)+O(C/l^{3/4})$. Its complement is a vertex cover and conversely, so the bipartite matching theorem gives the claim. All high-probability events can be imposed together before the trimming in Section 3.

## 5. Why the order input matters

Take any triangle-free graph $F$ without isolates on $S$ with maximum independent set $I$. Direct all edges touching $I$ towards $I$ and orient the rest arbitrarily. For each $i\notin I$ add a tip $x_i$ adjacent to $i$ and its outneighbours. The tips form an independent set $X$. There is no four-clique. Every edge of $F$ has its tail's tip and every spoke belongs to a triangle since each tail sees $I$. The only triangles are these directed stars, by triangle-freeness of $F$.

For any $A\subseteq S$ the points of $X$ that must be omitted are precisely the tips of nonsinks in $F[A]$. The sinks are independent, so the largest selection with base part $A$ has size $|X|+\#\text{sinks}\le |S|$. Thus $S$ is exact and **no** owner set forces more omissions from $X$ than its size. Taking triangle-free Ramsey extremizers of growing independence number (no isolate, since replacing one by an edge increases order) gives $|X|=(1-o(1))|S|$. This family is below first-failure order and every tip has blocker matching number one. It fails the input to Section 3.

The theorem forces expensive classes for a jointly chosen partition. It does not force this price for arbitrary transversals, nor prevent replacing omitted tips by new entrants. In particular $S$ itself is still a completion. [Local checks](split_pairs.py) cover the allocation, release probabilities and star control. This is a symbolic paper proof.
