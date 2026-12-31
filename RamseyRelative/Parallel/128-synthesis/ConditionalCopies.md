# Forcing several requests through the same prescribed set

**Follow-up.** [Mixed conflicts](MixedConflicts.md) excludes the sparse remainder of Section 4 and gives a quantitative common sample without the density hypothesis.

[UniversalPaths](UniversalPaths.md) enforces exclusions between sources. Here the cost of enforcing exclusions is measured without identifying any private vertices. One can prescribe a safe seed, clear its conflicts once, and spend the entire copy budget on labels which must then occur **together with that seed**. The rank test is exact for the indicated output. In the uniformly bare case it gives many near-maximum witnesses through the seed with disjoint remainders and positive simultaneous demand on one common sample.

## 1. A common price for exclusion

Take a four-clique-free graph $G$ of intrinsic safe rank $C$ and order $n$. Safety excludes bare edges and triangles. Delete $Y$ and recompute the conflicts in $H=G-Y$. Fix any safe $P$ in $H$, $p=|P|$. Hit all conflicts meeting $P$ at vertices outside $P$, using a set $D$. This is a singleton and pair cover. It can include arbitrary additional deletions. Put
$$
 R=H-(P\cup D),\qquad K=|Y|+p+|D|.
$$
For each vertex $i$ of $R$ take an integer $h_i\ge0$, write $h(A)=\sum_{i\in A}h_i$, and set $b=h(V(R))$. Replace $i$ by $1+h_i$ independent twins with complete adjacency along edges. The output has order $n-K+b$ and **exact** rank
$$
 C-p+\max_{U\ {\rm intrinsically\ safe\ in}\ R}
                 \{h(U)-d(U)\},\qquad d(U)=C-p-|U|.                 \tag{1}
$$
Indeed no support is lost in a positive blow-up of $R$, and safe sets project and lift. Every such $U$ is safe in $H$ and all of $P$ can accompany it in $H$. Hence $d(U)\ge0$. In particular $S=P\cup U$ is safe in the original graph. Computing conflicts in $R$ can improve the test over just checking extensions of $P$ in $H$.

Suppose now $n=L(C)>M(C)$ at the least failing cap, with the notation of [DistanceRecovery](DistanceRecovery.md). Set $B_0=0$ and $B_j=n-M(C-j)$ for $1\le j\le C$. For every such experiment
$$
 \boxed{\,b+B_j>K\quad\Longrightarrow\quad
       \exists U:\ h(U)>d(U)+p-j.\,}                               \tag{2}
$$
Otherwise (1) gives order above $L(C-j)$ at cap $C-j$. For $j=0$ this gains order directly. For $j>0$ the contradiction uses the smaller-cap theorem. The best threshold comes from the least qualifying $j$. No regularity of the jumps is needed.

**Incompatible requests.** For $j=p>0$ take uniform request $h>0$ on $I\subseteq V(R)$. If all extensions of $P$ meeting $I$ have deficit at least $h|S\cap I|$, then
$$
                h|I|+B_p\le K.                                    \tag{3}
$$
In particular the same price applies if no active selection through the seed can contain a second source, when $P$ already contains a source, $I$ consists of other sources and activity includes every selection with $h|S\cap I|>C-|S|$. It suffices to assume exclusion on inclusion-maximal selections of $H$, since extension only increases activity. The test prices the union of all excluded sources in one operation, even when every exclusion is enforced by the same part of the graph. Requests lost in clearing $P$ are excluded from $b$.

At $j=0,h=1$ the conclusion is stronger. More than $K$ available labels force a selection with **at least $p+1+d(U)$ distinct labels** in addition to the prescribed seed. This is a test of co-occurrence at variable deficit. The usual single-vertex rank-loss estimate would not force any labels in a specified region.

## 2. Repeated use with a common sample

Take a candidate sample $I$ anywhere in $G$, with unit requests. Assume every original safe set meets $I$ in at most $a$ vertices. Set $Y=\varnothing$, take an arbitrary original safe seed and clear all its external neighbours, initially costing $K_0\le p(C+1)$ including the seed. Each vertex has degree at most $C$ since its neighbourhood is safe. We may prescribe further avoided points outside the seed, counted in $K_0$.

For any integer $l\ge1$, if
$$
               |I|>2(K_0+(l-1)C),                                  \tag{4}
$$
there are $l$ safe sets $P\cup U_i$ pairwise intersecting exactly in $P$, with
$$
         p+d_i<|U_i\cap I|\le a,\qquad d_i=C-p-|U_i| .
$$
Clear all earlier petals before the next test. At step $i$ the total cost $K$ is at most $K_0+(i-1)C$, and at least $|I|-K>K$ labels survive. Apply (2) at zero. Each petal is intrinsically safe in its own remainder. These sets need not be inclusion-maximal in $G$ and enlarging them might lose disjointness. Their simultaneous demand persists under enlargement.

There is a useful tradeoff. With uniform integer request $h$ it suffices that $h(|I|-K)>K$ at each step, and the upper bound on $p+d_i$ becomes $ha$. If the cleared sets meet few labels use the exact remaining count instead.

## 3. A bare-edge condition at Ramsey order

Here is a sufficient condition for a single sample with $|I|/C\to\infty$ and $a=o(C)$. Work along a sequence with $C\to\infty$, $n=O(C^2/\log C)$ and a region $W$ of order $N=\Omega(C^2/\log C)$. Suppose for each fixed $\delta>0$ every subset of $W$ of size at least $\delta N$ contains a vertex of degree at least $\beta_\delta C$ within the subset along **original bare edges**, for some $\beta_\delta>0$ independent of $C$. Only this section is asymptotic.

Fix $L\ge1$ and $0<\epsilon<1$, and take a uniform sample of $m=\lceil LC\rceil$ points in $W$. With probability tending to one no safe set meets the sample in $\epsilon C$ or more points. To see this, run a deterministic maximum bare degree algorithm on $W$ for an independent set of the bare graph inside the sample. While more than $\delta N$ vertices remain, inspect a maximum-degree vertex, breaking ties by fixed order. If selected, record it and discard it and its neighbours. Otherwise discard it alone. The record has length at most $r=\lfloor N/(\beta_\delta C)\rfloor=o(C)$. As an unordered set it determines the remaining region by replaying membership in the record. All unrecorded selected points lie in that region.

For a fixed possible record of size $i$, condition on its inclusion in the sample. The other $m-i$ points are uniform off the record. The chance at least $q=\lceil\epsilon C/2\rceil$ land in the remaining region is at most $\binom mq(2\delta)^q$ for large $C$, by a union bound over sample positions. Summing the record inclusion probabilities over all size-$i$ sets gives $\binom mi$. Hence the failure probability is bounded by
$$
        \left(\sum_{i=0}^r\binom mi\right)\binom mq(2\delta)^q=o(1).
$$
Choose $\delta$ small enough in terms of $\epsilon,L$ for the last two factors to be exponentially small in $C$. The first factor is $\exp(o(C))$. Every originally safe set induces an independent set of the bare graph. Let $L$ tend to infinity sufficiently slowly with $\epsilon=1/L$ by diagonalization.

Consequently for some $l\to\infty$ the **same** sample works in Section 2 for every safe seed of size at most $l$, even avoiding a further $lC$ points outside it. For instance take $l=\lfloor L/10\rfloor$. The witnesses have deficit $o(C)$, and each carries more distinct requests than the seed size plus its actual deficit. The sample itself is independent of the seed, the avoided points and the chosen witnesses.

## 4. Triangle witnesses or a sparse triangle remainder

The same conclusion holds under a weaker hypothesis using both types of original conflicts. Put $D=\lceil A N/C\rceil$. For each fixed $\delta>0$ and arbitrarily large fixed $A$, suppose that eventually **each** region of size above $\delta N$ has either

* a vertex with at least $D$ original bare neighbours there, or
* a collection of at least $2ND^2$ original triangles there with each pair occurring at most $D$ times in the collection.

The second alternative can use a different collection in each region. The first condition of Section 3 implies the new hypothesis since $N/C=o(C)$. The record bound now needs only to be sufficiently small compared with $C$ for each fixed $L,\epsilon$.

Maintain an initially empty auxiliary graph on the remaining vertices. Its edges are pairs excluded by previously recorded points of the selected safe set. Use deterministic tie-breaking throughout.

1. If an auxiliary degree is at least $D$, inspect such a vertex. Otherwise, if there is a bare degree at least $D$, inspect such a vertex. In either case skip an unselected vertex by deleting it alone. Record a selected vertex and delete it with those neighbours.
2. Otherwise use the triangle collection. The fewer than $ND/2$ auxiliary edges spoil at most $ND^2/2$ triangles by containing a pair of the triangle. Among unspoiled triangles some vertex lies in at least $D^2$ by averaging. Inspect it. Delete it alone if unselected. If selected, record it, add all opposite pairs of its unspoiled triangles to the auxiliary graph, then delete it.

Auxiliary edges never join two remaining selected vertices. Each addition round inserts at least $D^2$ new edges and increases each degree by at most $D$. The maximum degree always stays below $2D$. At most $2ND$ edges are ever inserted, counting each when its first endpoint disappears and finishing the count by clearing the final region. Hence at most $2N/D$ records arise in step 2 and at most $N/D$ in step 1. Replay uses just the record. Apply the sample estimate of Section 3 with $r\le3C/A$, first choosing $\delta$ small and then $A$ large so that $r<\epsilon C/2$ and the binomial sum costs less than half the exponential saving in the exponent. This proves the same simultaneous conclusion.

**What can escape.** If this hypothesis fails, along a subsequence some regions of size above $\delta N$ have maximum original bare degree below $D$ and no indicated triangle collection, for fixed $\delta,A$. Take a maximal collection subject to pair capacity $D$. Delete every saturated pair and every original bare edge. This costs at most
$$
                 3(2ND^2)/D+ND/2=O(N^2/C)=o(nC).
$$
Every remaining triangle was in the collection, since otherwise it could be added. There are fewer than $2ND^2=O(N^3/C^2)$ remaining triangles.

Run [TwoScales](TwoScales.md) inside that region with these edges forbidden. Its expanding graph $J$ must be of the triangle-rich type. It has $\Omega(nC)$ edges and mean internal triangle count per edge at most $O(C/\log^2 C)$, while every edge has at least $C^{1-\alpha}$ internal tips for the chosen fixed exponent. This does not preclude such a $J$. A single minimum-degree bare graph alone would not give the hereditary condition. This extraction and the order upper bound when supplied by TwoScales inherit its external independence estimate. The finite prices and sampling proofs are independent of that input. No rank of a residual graph is used as a cap for a recovery.

[Checks](conditional_copies.py) compare (1) with actual positive blow-ups, including lost tips, and verify the sample record bound on small graphs. The test does not give the disjoint blocker assignments of RequestGraph for this sample. It remains open to exploit these co-occurrences for a gain at maximum order or obtain equivalent control in the sparse triangle remainder.
