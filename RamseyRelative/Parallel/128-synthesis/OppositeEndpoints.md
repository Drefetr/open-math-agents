# Opposite endpoints force a linear union of omissions

**Theorem.** Use a four-clique-free graph of safe rank $C$ and order $n\ge M(C)=R(3,C+1)-1$ in which erasing every edge admits a safe $(C+1)$-set. This includes the [maximum-order choice with both tie-breaks](DistanceRecovery.md) at a first failure. Prescribe any fixed positive number $h$ of maximum safe sets $T$. In any fixed positive fraction of the graph one can choose independent labels $I$ of size $\Theta(C/\log C)$ outside all of them, and find an independent set $X$ of $\Omega(C)$ neighbours outside all the maxima. Independence is separate on the two sides.

For each $x\in X$ choose **any** incident label $i\in I$ and **any** excess witness $W$ after erasing $ix$. Use $S=W-\{x\}$. For every prescribed $T$ simultaneously,
$$
 \boxed{\quad \left|\bigcup_S (S-(T\cup I))\right|=\Omega(\sqrt C).\quad} \tag{1}
$$
The opposite endpoints are dropped before counting. Even witnesses chosen adversarially must supply this many distinct extras. The theorem strengthens [FirstOmissions](FirstOmissions.md) for a collection reaching sufficiently many independent opposite endpoints. It does not apply to just one arbitrarily chosen edge per label.

## 1. A finite inequality for any list

Freeze the original bare edges and triangles as conflicts. For now take any maximum $T$, any independent $I$ disjoint from it, and any ordered list of the erasures above. Let $X$ be the set of opposite endpoints reached, with no independence requirement here. Every original conflict inside $W$ uses both erased endpoints. Hence $S$ and $W-\{i\}$ are original maxima.

Write $D=\bigcup_S(T-S)$, $U=I\cap\bigcup S$, $Y=\bigcup_S(S-(T\cup I))$, $q=|Y|$, and $a=|U|+q$. For each entrant $v\in U\cup Y$ write $K_v=T-S$ at its first appearance. Define
$$
 d_I(t)=|N(t)\cap I|,\qquad H=\sum_{t\in T:\ d_I(t)\ge2}d_I(t),
 \qquad P=e(G[Y])+\sum_{y\in Y}|N(y)\cap K_y|.
$$
Then
$$
 \boxed{\quad \alpha(G[X-T])\le |D|\le 2a+H+2P+e_G(U,Y).\quad} \tag{2}
$$

Indeed $T-D$ is contained in every $S$ and misses $i$, so it is contained in $W-\{i\}$ with $x$. Every independent subset of $X-T$ can therefore enter $T-D$ simultaneously, since a conflict cannot use two of its points. This is where the other maximum from each erasure matters.

For the upper bound, use two passes in the same order. At each step remove all first-time entrants from $S$ and restore a specified subset of the points of $T$ missing for the first time. Any conflict uses exactly one restored point and a pair occurring together for the first time in $S$. Indeed it needs an old entrant, and at that entrant's earlier appearance all the restored points were present. Thus a bare pair or two restored points are impossible. If the opposite pair had occurred before, the whole triangle would already have occurred.

As in [the first-omission matching](FirstOmissions.md#1-charge-a-point-only-when-it-first-disappears), within a pass the total restored is at most $a$ plus a number of actual triangles with distinct restored points and distinct opposite pairs. For completeness, match restored points to opposite pairs in the conflict incidence graph at each step. A vertex cover destroys all conflicts by dropping the covered points and one endpoint per covered pair. The cap and bipartite matching theorem give the claim. A pair of entrant $v$ and base point $w\in T$ requires $w\in N(v)\cap K_v$.

* First restore only points seeing exactly one label, whose label has not appeared strictly earlier. No retained label sees a restored point. Thus the pair count is at most $P$. For each $i\in U$, every private point of $N(i)\cap K_i$ was restored by its first omission, at or before the first appearance of $i$. All remaining incidences cost at most $H$. Hence $\sum_{i\in U}|N(i)\cap K_i|\le a+P+H$.
* Now restore all first omissions. The pair count is at most $P+e_G(U,Y)+\sum_{i\in U}|N(i)\cap K_i|$ by independence of $I$. This proves (2).

The two passes may use the same triangle. The factor two allows this. In each pass only actual matched pairs are needed in the corresponding counts.

If each label has two blockers on $T$ disjoint within and across labels, every $S$ omits at least $2|S\cap I|$ points of $T$. Thus $|T-S|\le2q$. With $b=\max_v d_I(v)$, (2) gives
$$
          \alpha(G[X-T])\le 2(|I|+q)+H+5q^2+bq. \tag{3}
$$

## 2. Choosing labels with many opposite endpoints and few shared contacts

We give the details because the error $H$ must be small **relative to the number of independent opposite endpoints**. Use the [independence and Ramsey inputs of PatternSampling](PatternSampling.md#2-a-bare-or-triangle-alternative-in-one-prescribed-maximum). They give $n=\Theta(C^2/\log C)$, maximum degree at most $C$, and $\alpha(G[A])\ge c_1 |A|C/n$ for an absolute $c_1>0$. In any fixed positive fraction of the graph, $\Omega(n)$ vertices have degree at least $\delta C$ for some fixed $\delta>0$. Otherwise applying the same independence estimate with degree bound $\delta C$ to the low-degree part contradicts the cap for sufficiently small $\delta$.

After excluding the prescribed maxima and their single-swap entrants, at least $\gamma n$ such candidates remain for some $\gamma>0$. Indeed at most two outsiders can replace any one position, since they form a clique in its triangle-free neighbourhood. Each remaining candidate has two disjoint blockers per maximum by [StrictRequests](StrictRequests.md#1-at-most-two-entrants-per-position). Fix them now.

Take a uniform sample of $\lfloor\theta n/C\rfloor$ vertices from the **whole graph**, where $\theta>0$ is a sufficiently small constant. Retain only candidates. Discard a sampled candidate if it sees another sampled vertex or any point of its chosen blockers sees another sampled vertex. The survivors are independent with private blockers. Given that a candidate was sampled, the probability of discarding it is at most $(1+4h)\theta$, since each other vertex has conditional probability at most $\theta/C$. Let $Z$ be the size of the union of the survivors' neighbourhoods. Expected total surviving degree is at least $\gamma\delta\theta n/3$ for large $C$. Repetitions in the union cost at most the sum over vertices of the number of unordered pairs of sampled neighbours, of expectation at most $n\theta^2/2$. Consequently $\mathbb E Z\ge A\theta n$ for a constant $A>0$ independent of sufficiently small $\theta$.

The fixed sample size gives $Z\le\theta n$. Thus $Z\ge A\theta n/2$ with probability at least $A/2$. On this event removing the $h$ maxima from the neighbourhood union leaves an independent subset $X$ of size at least $B\theta C$ for some constant $B>0$ independent of $\theta$.

For each $T$ bound $H$ by the sum of $d(d-1)$ over its points, with $d$ the sampled neighbour count before discards. Its expectation is at most $\theta^2 C$ by the two-point sampling probability. By Markov the probability that $\sum_T H>B\theta C/2$ is at most $2h\theta/B$. Choose $\theta$ small enough for this to be below $A/4$. Also the chance some vertex sees at least $j=\lceil\log C\rceil$ sampled points is at most $n\binom Cj(\theta/C)^j=o(1)$ by a union bound. Fix an outcome meeting all conditions. Its label count is at least $Z/C$.

Apply (3) to each maximum. We have $|I|=O(C/\log C)$, $b\le\lceil\log C\rceil$, and $|X|-H\ge B\theta C/2$. This proves (1). The same conclusion holds for any larger witness list containing the chosen records.

## 3. What equality in scale would require

If $q=O(\sqrt C)$, terms $2a$ and $e_G(U,Y)$ are $o(C)$, while $|D|-H=\Omega(C)$. Thus the two passes require $\Omega(C)$ actual triangle charges of types $Y,Y$ or $Y,T$, in at least one pass with distinct opposite pairs and distinct restored points. Either a positive density of pairs of extras is used, or $\Omega(\sqrt C)$ extras each use $\Omega(\sqrt C)$ marked contacts to points absent at their first appearance. The latter follows from $|K_y|\le2q$. In the absence of both concentrations $q/\sqrt C$ cannot stay bounded.

The [quadratic control](FirstOmissions.md#3-a-quadratic-control-with-actual-erasures) has only two neighbours per label and cannot supply the high-degree label selection used here. The proof does not exclude concentration at the new scale or yield mark descent.

[Checks](opposite_endpoints.py) exercise actual erasures, both restoration matchings, shared incidences and the opposite-endpoint lower bound on small graphs. This is a paper argument.
