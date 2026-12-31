# Matching colours across different links

**Result.** In any minimum-marked first failure, the number of marked vertices at pairwise distance at least five is
$$
                        O((C\log(2C))^{1/3}).
$$
The same bound holds for the diameter. There is no hypothesis on the chromatic numbers of the links or on starting a [guard extension](GrowingVetoes.md). The exact finite inequality (2) counts traces of a single erasure. In particular two sufficiently distant five-colourable links already contradict one marked erasure.

## 1. Two colours have to survive at every centre

Use [one first failure](StructuralGuide.md) of order $M(C)+1$ with $M(C)=R(3,C+1)-1$. A safe set avoids triangles and bare edges. Fix a marked edge $uv$ and put $H=G-uv$, $Z=N_G(u)\cap N_G(v)$. Take $m$ centres at distance at least four from **both** endpoints and at pairwise distance at least four. For each centre $i$ write $B_i$ for its bare neighbours and $L_i$ for the graph on its marked neighbours. Fix any proper colouring of $L_i$ with two reserved colours and $r_i$ ordinary colours, permitting empty classes.

Use the [three lists](ThreeVetoes.md). Join $Z$ to all centres, $u$ to all first reserved classes and all $B_i$, and $v$ to all second reserved classes. These are bare additions. Indeed each centre is at distance at least three from $Z$, all neighbours used are at distance at least three from the assigned endpoint, and the lists are independent and disjoint from the guards. Call the result $H_0$.

Every safe $(C+1)$-set $W$ in $H_0$ contains $u,v$ and a point of $Z$, since its only possible original conflicts are triangles through $uv$. Thus $W$ avoids all lists and $W-v$ is an original maximum. Returning $i$ to that maximum must fail by some selected edge of $L_i$. Both its ends use ordinary colours and these are different. This holds simultaneously for every centre. Such witnesses exist by minimum markedness. In particular $r_i\ge2$ and $\chi(L_i)\ge4$ when using minimum colourings.

## 2. A common random choice of bare contacts

Take **any triangle-free graph** $F$ on the centres. On each edge $ij$ independently choose a uniform injection of the smaller ordinary palette into the larger, breaking ties arbitrarily. Between corresponding classes add every pair whose ends have no common neighbour in $H$. All are nonedges by separation. Ordinary points received no additions in the first stage, so the common-neighbour test is unchanged in $H_0$.

All additions remain bare. A triangle with one new cross edge fails the test. Two incident cross edges ending in the same other link reach one independent class by injectivity. If they end in different links, the ends have no original contact and a third cross edge would give a triangle in $F$. This proves the claim also for simultaneous choices on cycles.

The result has fewer marks than $G$. Hence **every** injection system leaves some $H_0$ witness. No witness is prescribed before choosing the injections.

For each $H_0$ witness fix one selected link edge per centre, for example the first in a fixed ordering. Let $\mathcal P$ be the set of distinct resulting tuples of actual edges. For $P\in\mathcal P$ and $ij\in F$, let $a_{ij}$ be the number of pairs across its two edges with no common neighbour in $H$, and $b_{ij}$ the number of two-edge matchings among these pairs. Write $r=\max(r_i,r_j)$. The probability of avoiding all those contacts is
$$
                q_{ij}(P)=1-\frac{a_{ij}}r+
                                  \frac{b_{ij}}{r(r-1)}.              \tag{1}
$$
Each of the four positions has probability $1/r$ of being matched. Only disjoint positions can occur together and no three can occur. Independence across $F$ and the union bound give
$$
                1\le\sum_{P\in\mathcal P}\prod_{ij\in F}q_{ij}(P).
$$
Thus at distance four even the omitted contacts have an interpretation by actual common neighbours on paths between the centres.

If every edge of $F$ spans distance at least five, only the unordered pair of colours at each centre matters. Let $\mathcal D$ be the distinct tuples of such colour pairs from $\mathcal P$. Now $a=4,b=2$, and
$$
 \boxed{\quad
 1\le |\mathcal D|\prod_{ij\in F} q(\max(r_i,r_j))
 \le \prod_i\binom{r_i}2\prod_{ij\in F}q(\max(r_i,r_j)),
 \qquad q(r)=\frac{(r-2)(r-3)}{r(r-1)}.\quad}                       \tag{2}
$$
Indeed tuples with the same colours have identical avoidance events. For $r=2,3$ the probability vanishes. Thus if two of these centres are at distance at least five and both links are five-colourable, matching their three ordinary colours directly gives descent. For larger palettes the product charges all interactions at once.

## 3. A packing bound without a growth hypothesis

Take $m$ centres at pairwise distance at least five as in section 1. For any $t\ge2$ of them with chromatic numbers at most $r+2$, pad to a common $r$. Use a balanced complete bipartite $F$ on these centres. For $r\ge4$, $q(r)\le\exp(-4/r)$ by factoring the two avoidance probabilities. Thus
$$
  1\le \left(\binom r2\right)^t q(r)^{\lfloor t^2/4\rfloor},
  \qquad t-1/t\le 2r\log r.                                        \tag{3}
$$
Here and below an unqualified log is natural. At the median, take $t=\lceil m/2\rceil$ lowest chromatic numbers and $r$ the largest of these minus two. For large $m$, (3) gives $r=\Omega(m/\log m)$, also immediate if $r>m$. At least half the centres have chromatic number at least $r+2$.

For completeness, a triangle-free graph of chromatic number $k$ has order $\Omega(k^2\log k)$. Here is a direct proof. For order $n$ and maximum degree $D$, choose an independent set uniformly among all independent sets and let $p$ be its expected density. At a uniformly chosen vertex expose the set outside its closed neighbourhood. If $z$ neighbours are still available, the conditional probability of choosing the vertex is $1/(1+2^z)$ and the expected chosen neighbour count is at least $z/4$, since its neighbourhood is independent. By averaging and convexity,
$$
                2p\ge 2^{-\mathbb E z}\ge 2^{-4Dp}.
$$
Hence $p\ge(\log_2 D)/(8D)$ for $D\ge16$, since a smaller value would give $2p< D^{-1/2}$. Either $D\ge\sqrt{n\log n}$ and a neighbourhood suffices, or the density bound gives an independent set of size $\Omega(\sqrt{n\log n})$ by monotonicity of $(\log D)/D$ for $D\ge16$. Bounded degrees follow by greedy colouring. Repeated removal gives $O(\sqrt{n/\log n})$ colours. Indeed until the order falls below $\sqrt n$, each removal from order $j$ decreases $\sqrt j$ by $\Omega(\sqrt{\log n})$, and the last $\sqrt n$ vertices take $O(n^{1/4})$ colours by removing sets of size $\Omega(\sqrt j)$. Inverting gives the claim.

All open neighbourhoods of the centres together form **one originally safe set**. They are disjoint and anticomplete, and within each, every edge has a tip at the centre and no triangle can occur by four-clique exclusion. Consequently
$$
 C\ge\sum_i |L_i|\ge\Omega(m r^2\log r)
                 \ge\Omega(m^3/\log m).                             \tag{4}
$$
For a finite version use the recursive $b_k$ of [GrowingVetoes, section 5](GrowingVetoes.md#5-one-cap-for-the-entire-sequence) in place of the asymptotic link bound, giving $C\ge(m-t+1)b_{r+2}$ for $t\ge2$.

Now start with **any** packing of marked vertices at pairwise distance at least five. Take one as $u$ and any marked edge $uv$ there. All remaining centres meet the distance assumptions. This proves the stated packing bound since $m\le C$. A maximal such packing covers the marked vertices by radius-four balls. By [the unmarked endpoint theorem](BipartiteVeto.md#common-neighbours-and-paths-of-length-exactly-three) every unmarked vertex is within three of every marked vertex, and some mark exists by Ramsey order. Thus these balls cover the whole graph. In particular one ball contains $\Omega((M(C)+1)/(C\log(2C))^{1/3})$ vertices. The diameter bound follows also by taking every fifth vertex along a geodesic when all vertices are marked. If any vertex is unmarked the diameter is at most six, using a marked intermediate for two unmarked vertices and conversely.

## 4. Scope

The argument bounds separation. It does not rule out a graph concentrated within a few short-distance balls. At distance four, (1) may be one even on a pair of selected edges. The proof does not assume a random graph models a first failure. Randomness chooses legal modifications of that single graph.

[Checks](colour_matchings.py) verify the injection probabilities, simultaneous additions and a distance-four control. The general proof is on paper.
