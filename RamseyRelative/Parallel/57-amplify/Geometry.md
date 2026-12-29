# Supports and single-layer witnesses

All parameters below are finite. The support weight and the edit budget have different roles.

## 1. Balls

Write $B(z)$ for the Hamming ball of radius $t$ about $z$, identify strings with subsets, and write $\bar z$ for the complement. Take
$$
 d=4000(h+1),\qquad t=3d-1,\qquad n=3t+1,\qquad
 r=\sum_{j=0}^t {n\choose j}.
$$
In the binary cube on $n$ coordinates join points at distance at least $2t+1$. This gives a triangle-free graph since three pairwise distances sum to at most $2n$. Its neighbourhoods are exactly $N(v)=B(\bar v)$, and independent sets have diameter at most $2t$.

We use the even case of the Kleitman diameter theorem with uniqueness (see the [discussion after (2.10)](https://www.renyi.hu/~pfrankl/2017-3.pdf)). Here is a proof to fix the equality case. For $N\ge 2t+1$ a family of diameter at most $2t$ on $N$ coordinates has size at most $\sum_{j=0}^t{N\choose j}$. For $N\ge 2t+2$ equality gives a ball.

First prove the bound for families with all pairwise unions of size at most $2t$, including self-unions. Shift a larger coordinate to a smaller one when only the larger occurs and the replacement set is absent. Do this for the entire family at each shift. A union that grows must use a shifted set and an unshifted set containing only the larger of the two coordinates. The latter's replacement was present, so the old first set and that replacement already had the new union. Iterate to stability by decreasing the sum of coordinate labels.

For $t=0$ the bound is immediate, and at $N=2t+1$ use complementary pairs. Otherwise split at the last coordinate. The sets omitting it have union bound $2t$. Those using it, stripped of it, have union bound $2t-2$. Indeed a stripped union of size $2t-1$ would let us shift the last coordinate of one original set outside their original union and compare with the other. Induction and Pascal give the bound. At equality the stripped family is all sets of size at most $t-1$ by the equality induction for unions. No set of size at least $t+1$ omitting the last coordinate is possible. Take $t+1$ elements of it and compare with a disjoint $t$-set containing the last coordinate. Thus equality forces the standard ball for unions, as the shifts preserve the size distribution.

For diameter, repeatedly compress a coordinate by putting all singleton fibres at bit zero and leaving double fibres alone. Diameter cannot grow since a newly farther pair would use an unchanged upper point with a lower mate, giving the old reversed pair. At stability we have a downset, so the union bound holds by removing the intersection from one member. At equality undo each compression starting with a ball. The compressed ball has centre bit zero there. Over the other coordinates singleton fibres occur on the $t$-shell about the remaining centre. Their old bits agree on disjoint $t$-sets of differences by the diameter bound. This disjointness graph is connected since two $t$-sets differing by one exchange have a common disjoint $t$-set on $N-1\ge2t+1$ coordinates. Thus the old shell bit was constant, giving another ball.

## 2. An irregular weighted index graph

Write $0=\varnothing$ and
$$
 S=N(0),\qquad H=\{x:|x|=2t+1\},\qquad S^+=S\setminus H.
$$
In the index graph $J$ keep all nonzero points with weight two. Replace zero by two independent points $a,b$ of weight one. Both see all of $H$. Partition $S^+$ into two parts and let each see just its own part outside $H$.

Choose the partition so **every** ball with centre size at least $t+2$ meets both parts. Such a ball contains at least $\binom t2$ high points. For centre size from $t+2$ through $2t$ extend to size $2t+2$, with at least two coordinates added and at least two unchosen. At $2t+1$ add two. At $2t+2,2t+3$ exchange one inside for one outside, and at larger sizes delete two. Independent fair parts therefore fail with probability at most $2^{n+1-\binom t2}<1$. One may take the lexicographically first successful partition.

The operation preserves triangle-freeness. Boundary indices have degree $r+1$, high indices have degree $r$, and the split points have smaller degrees. We use no regularity or diameter-two hypothesis on $J$.

Maximum independent weight is $2r$. The entire list of maximum supports is as follows.

* $\mathcal A$ consists of balls $B(z)$ with $|z|\ge t+1$.
* $\mathcal B$ consists of balls $B(z)$ with $|z|\le t$, replacing 0 by **both** $a,b$.

Indeed each ball avoiding 0 meets $H$, by taking a nested set of size $2t+1$. Hence even one split point prohibits $r$ nonzero points. To reach $2r$ with either, one needs both and $r-1$ nonzero points avoiding $S$, precisely the second case by restoring zero. We call this restoration collapsing a support. For $|z|=t+1$ the $S$ part of $B(z)$ is exactly the boundary extensions of $z$.

**Intersection fact.** Two radius-$t$ balls whose centres have distance at most $2t$ intersect in at least two points. At distance below $2t$ they have two points at Hamming distance one in common, by taking middle points on a shortest path (for even positive distance use a midpoint and the next point, for equal centres flip one coordinate). At distance $2t$ take all midpoints. If the whole intersection lies in $H$, the distance must be $2t$ and the centres comparable by inclusion. Otherwise exchanging two steps of opposite weight change varies the midpoint size. Thus the smaller centre has size $t+1$ and the larger is the full ground set. The intersection is all boundary extensions of the smaller.

In particular any two nonadjacent nonzero indices, including coincident ones, have a common **nonzero** neighbour by intersecting their complementary balls. If one is in $S$, such neighbours are outside $S$. For a split point and a nonzero $j\notin S$, choose a boundary point meeting $j$ in $\max(0,|j|-t)$ coordinates. Its distance from $j$ is at least $2t+1$. We never need a common neighbour between a split point and an unassigned high index.

## 3. Single-layer supports with simultaneous avoidance

Partition all but one coordinate into $t$ blocks of three. Call the unions of $d$ entire blocks distinguished centres. They have size $t+1$. For **every** $(t+1)$-set $z$ choose an extension $f(z)\in H$ which completes no further block. This can be done greedily since even allowing only two coordinates from each nonfull block gives capacity at least $2t+1$ including the spare coordinate. Put
$$
 T=S^+\ \cup\ \{f(z): |z|=t+1\}.
$$
Every $\mathcal A$ support meets $T$. For distinguished $z$ the ball $B(z)$ meets $T$ **only** at $f(z)$. Indeed $f(y)$ containing $z$ requires $y$ already to contain those $d$ blocks, hence $y=z$. Write $\mathcal P$ for these distinguished balls. This is why the private core construction uses a subset of the indices in $S$.

**Avoidance lemma.** For any list of at most $8h$ nonempty cube points $x$ there is a distinguished centre $z$ satisfying
$$
 |x\cap z|<|x|/2
$$
simultaneously for all of them. Consequently a member of $\mathcal P$ misses the whole list. Removing one coordinate from $z$ gives a radius-$t$ ball through zero still missing the list, before splitting zero.

Choose each block independently with probability $2/5$. For a fixed $x$ let $V$ be the size of its intersection with the union. Its expectation is at most $2|x|/5$ and its variance at most $(6/25)3|x|$, by squaring block sizes of at most three. By Chebyshev the probability of $V\ge |x|/2$ is at most $72/|x|$. For each such failure discard all chosen blocks meeting that $x$, at most $|x|$ discards. The expected remaining number is at least
$$
 (2/5)(3d-1)-72\cdot 8h>d.
$$
Take any $d$ survivors in a successful outcome. Discarding cannot hurt another inequality. The distance assertions follow by expanding symmetric difference, using strict inequality for the through-zero ball. This proof produces a finite deterministic family of witnesses. No random instance has to be certified.

## 4. The common upper star

Fix a singleton $v$ in the cube. Every maximum support meets
$$
 P_*=\{v\}\cup (N_J(v)\setminus H).
$$
Indeed if the collapsed support omits $v$, maximality gives an intersection with $B(\bar v)$. The intersection fact shows it cannot lie wholly in $H$ since $|\bar v|=3t$ is neither $t+1$ nor $n$. Zero is not a neighbour of $v$. Hence the hit is at an unsplit nonboundary label. This star has
$$
 u=|N_J(v)\setminus H|=r-{n-1\choose 2t+1}
$$
edges, as its boundary neighbours are exactly the boundary sets excluding its coordinate. The same star works even when there are no large classes at the boundary.
