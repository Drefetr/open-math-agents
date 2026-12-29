# A matching with unbounded transversal costs and empty near traces

**Paper counterexample to a deletion bound.** For every integer $r\ge2$ we give a $K_4$-free host with $S(G)=a+b-1$, an interface consisting exactly of a matching of bare pairs, and $s=\min(a,b)-2$. Both blocks have transversal number at least
$$
                 \frac12(32/27)^r .
$$
Each has an ambient near-maximum missing **all** endpoints. The minimum number of endpoints on a top in either block is exactly $h=\sum_{i=0}^r\binom{3r}{i}$. The same ranks and deletion obstruction hold intrinsically in the blocks. The construction permits a noncolourable host. We give a direct comparison, so this disproves bounded-cost deletion strategies only.

## 1. The cube used in the construction

Put $n=3r$, $N=2^n$ and let $Q$ be the graph on binary words of length $n$ with edges at Hamming distance **greater** than $2r$. The sum of the three distances of any triple is at most $2n$, so $Q$ is triangle-free. Its independent sets of maximum size are exactly the radius-$r$ balls, each of size $h$. Here is a self-contained verification of the diameter assertion.

For $d\ge2r+1$ a family of subsets of $[d]$ of symmetric-difference diameter at most $2r$ has size at most $B(d,r)=\sum_{j\le r}\binom dj$. For $d\ge2r+2$ equality forces a radius-$r$ ball. Induct on $d$, with $r=0$ immediate and the bound at $d=2r+1$ following from complementary pairs.

First compress down each coordinate, moving a set containing the coordinate to its deletion whenever the latter is absent, until stable. Then apply all left shifts to stability. Such a shift replaces $j$ by $i<j$ on a set containing $j$ but not $i$ when the new set is absent. Each operation decreases the sum of the indices in the family whenever it makes a change. Neither increases diameter. For a moved and an unmoved set, the distance can increase only when the unmoved set has the same original pattern on the affected coordinate or pair. Its shifted partner was then already present, giving the increased distance in the original family. Two moved sets preserve their distance. Left shifts preserve down-closure. Indeed for a moved set, deleting its new element gives an unchanged old subset, and deleting any other element gives a subset already present or moved with it. For an unmoved set whose subset could shift away, the corresponding shifted subset was already present, by down-closure from the unmoved set or its shifted partner.

Write $F_0,F_1$ for the sections without and with the final coordinate $d$, stripped of that coordinate. The first has diameter at most $2r$, and the second at most $2r-2$. Otherwise down-closure gives disjoint $A,B\in F_1$ of total size $2r-1$ or $2r$ by deleting their intersection. At $2r$, compare $A$ with $B\cup\{d\}$. At $2r-1$ shift the last coordinate of $A\cup\{d\}$ to a missing coordinate outside $A\cup B\cup\{d\}$ and compare with $B\cup\{d\}$. Stability puts the shifted set in the family. Both distances exceed $2r$. The two inductive bounds now add to the desired bound by Pascal's identity.

At equality $F_1$ must be a ball of radius $r-1$ centred at zero, by induction and down-closure. A nonzero centre would admit a boundary set containing a centre coordinate whose deletion takes it outside the ball. If $F_0$ contained a set of size $r+1$, a disjoint $(r-1)$-set in $F_1$ would violate the diameter condition after restoring $d$. Thus the compressed family is the zero ball.

Undoing left shifts keeps the zero ball because the number at each weight is invariant. For one inverse downward compression of a ball, consider fibres over the other $d-1$ coordinates, measured from the projected centre. Below distance $r$ both bits occur, above it neither occurs. At distance $r$ just one bit occurs. Any two disjoint $r$-sets of differences must use the same bit, by diameter. Their disjointness graph is connected since two $r$-sets differing by one swap have a common disjoint $r$-set when $d-1\ge2r+1$, and swaps connect the level. Hence the boundary bit is constant, giving a ball again. This proves the assertion, including uniqueness up to centre, for the required $d=3r$.

Each vertex is in $h$ of the $N$ balls. The elementary estimate
$$
                  h\le 2^r(1+1/2)^{3r}=(27/4)^r
$$
follows by weighting level $j\le r$ by $2^{r-j}\ge1$ and extending the sum.

### A deterministic matching of balls

Work over binary addition. On every triple of coordinates take the same invertible linear map with columns $110,101,111$, and let $L$ be the block diagonal map. Every three-bit word is $x+Ly$ with both inputs of weight at most one on that triple. The three units, zero and the columns are covered directly, and $011=100+111$. Hence for any centres $p,q$ one can write $p+Lq=x+Ly$ with $|x|,|y|\le r$. This gives $p+x=L(q+y)$. Thus every pair of balls meets under the matching of a right label $j$ to the left label $Lj$. The map is a permutation of labels. No adjacency preservation is needed.

## 2. The two main blocks

Let $A$ denote the radius-$r$ ball at zero and $z$ the all-ones word in a cube. A maximum ball avoiding $A$ has centre of weight greater than $2r$, since two radius-$r$ balls intersect exactly at centre distance at most $2r$. It therefore contains $z$.

Build a block $B$ as follows.

1. Start with an outer $Q$. At each outer point $i$ place a disjoint private $Q_i$ and join $i$ to its copy $A_i$ of $A$. Denote its copy of $z$ by $z_i$.
2. Add $h-1$ independent vertices, each adjacent to all $z_i$ and to nothing else.

This is triangle-free because each added row is independent. Its order is $N+N^2+h-1$ and its rank is $R=Nh+h$. Without the last group each private cube contributes at most $h$, and the outer cube at most $h$. Equality is attained for any outer ball by using the ball at $z$ on each selected index and $A$ elsewhere. Every equality set must use $z_i$ for each selected outer $i$, by the preceding avoidance property. If any last-group vertex is selected, all $z_i$ are forbidden and each selected outer point costs at least one from its private cube. Thus the rank is then at most $Nh+h-1$, attained by taking the whole last group and all the $A_i$. This is a near with empty endpoint trace.

Use a left and a right copy of $B$, joining exactly $z_{Lj}$ on the left to $z_j$ on the right for each $j$. These bare edges form a matching. Every pair of tops violates one of them by the ball matching, and the union of a top with the opposite empty-trace near is safe. The joint rank is exactly $2R-1$. The minimum trace size is $h$ because the attaining tops just constructed have exactly the outer ball as trace.

**Transversal lower bound.** Given fewer than $N/(2h)$ deleted vertices in $B$, mark every index with a deleted outer point or any deleted point in its private cube. There is an outer ball avoiding all marked indices since each index meets only $h$ balls. Use the ball at $z$ in its selected private cubes. In every other private cube there is a ball avoiding the deletions by the same count. This still gives a top. Deletions of last-group vertices had no effect. The argument works for unrestricted deletions, including points away from the interface.

## 3. Noncolourability and the full separator debt

Fix any finite $K_4$-free noncolourable seed $W$ of order $w$. Such a seed is the edge-Ramsey graph used in [Release, Core and auxiliary pairs](../../Traces/Release.md#core-and-auxiliary-pairs), by Folkman's theorem. The construction also works with the empty seed for a triangle-free example. This seed is the only external existence input for the noncolourable version.

Use as a further piece a punctured cube $Q-z$. It has rank $h$ with exactly the $N-h$ balls avoiding $z$ as tops. Each hits $A$, and fewer than $(N-h)/h$ deletions cannot hit all tops. Since $h\le N/2$ by disjoint antipodal balls, this cost is at least $N/(2h)$.

* In $U$ put the left $B$, the seed $W$, and two separate punctured cubes per seed point. Each seed point sees exactly $A$ in each of its own two cubes, in addition to its seed neighbours. Put $a=R+2wh$.
* Set $s=a-2$. In $V$ put the right $B$ and two separate punctured cubes for each of the $s$ points in $D$. Put $b=R+2sh$. The points of $D$ are independent, each attached to $A$ in its own two cubes. Add no other edges besides the matching already specified.

Only the seed contains triangles. No attachment changes a seed marking, so the host is $K_4$-free and is noncolourable if $W$ is. Selecting a seed or separator vertex costs one from **each** of its two cubes, more than its own contribution. Consequently the ranks of $U,V$ are exactly $a,b$, $b\ge a$ since $s\ge w$, and the whole rank is $a+b-1$. Equality uses the top and near from §2, together with punctured-cube tops. Every top within a block is a product of a main-block top and punctured-cube tops with no seed point. The near with empty trace persists in each block. Fewer than $N/(2h)$ deletions still leave a product top. In particular, for sufficiently large $r$ neither side has a forced point. The bound diverges by §1.

Finally delete the internal edges of $W$ for the comparison. All remaining edges are bare in the new triangle-free graph. The two-cube charge per selected extra point and the matching argument still bound its independence by $a+b-1$. This gives the full order, including $D$, without smaller-cap induction. The counterexample concerns the cost of hitting maxima and the absence of a lower bound on near traces. It provides no obstruction to unrestricted comparison.

## 4. The same obstruction with equal block ranks

Even $a=b$ and $s=a-2$ can be imposed together. We give the incidence argument since merely copying the larger block to balance §3 would change the debt. Fix $r$ and hence $h$, and keep any fixed seed from §3.

**Auxiliary claim.** For all sufficiently large integers $T$, there exists a triangle-free graph $J$ on at least $3hT/2$ vertices with a four-element set $P_d\subseteq[T]$ at every vertex $d$. Adjacent vertices have disjoint sets and every independent $I$ satisfies
$$
                      \left|\bigcup_{d\in I}P_d\right|\ge |I| .
$$

To prove this, start with $2hT$ vertices and choose the four-sets independently and uniformly. Fix $\epsilon>0$ small enough that $2e^2h\epsilon^2\le1/2$, where $e$ is Euler's number. For $4\le j\le\epsilon T$ the probability that some $j$ indices contain all the sets of $j+1$ vertices is at most
$$
 \binom{T}{j}\binom{2hT}{j+1}(j/T)^{4(j+1)}
 \ \le\ \left(2e^2h(j/T)^2\right)^j\,2eh(j/T)^3 .
$$
Here the probability for one four-set is at most $(j/T)^4$ by sampling without replacement. The sum tends to zero since $\sum j^3 2^{-j}$ converges. Smaller $j$ are impossible. The expected number of intersecting pairs is at most $\binom{2hT}{2}16/T$. Fix a choice with the preceding small-set property and at most $T^{3/2}$ intersecting pairs, possible by Markov's inequality.

Independently add edges on the disjoint pairs with probability $T^{-3/4}$. Each subset of size $\lfloor\epsilon T\rfloor$ has at least $\epsilon^2T^2/4$ eligible pairs for large $T$. The probability of any independent set of that size is at most
$$
              2^{2hT}\exp(-\epsilon^2T^{5/4}/4)=o(1).
$$
The expected triangle count is at most $\binom{2hT}{3}T^{-9/4}=o(T)$. Hence one choice has no such independent set and fewer than $hT/2$ triangles. Delete one vertex per triangle. Independent sets in this induced graph remain small and cannot have union size less than their cardinality by the first property. This proves the claim. Any smaller order is available by restriction.

In $U$ take the construction of §3 with **$T$ additional** unattached punctured cubes. In $V$ take the right $B$ and $T+2w$ punctured cubes. Keep the matching. Before adding $D$ both ranks are
$$
                         a=b=R+h(T+2w).
$$
For large $T$ use $J$ restricted to $s=a-2$ points as $G[D]$. Attach each $d$ to $A$ in each of the four punctured cubes indexed by $P_d$ among the first $T$ on the right. There is no new triangle by disjointness on edges and independence within each row. A safe set uses an independent subset $I$ of $D$, forcing a loss of at least one in each touched cube, at least $|I|$ in total. Seed points are still charged on the left. The main blocks still cost one across the matching. The whole cap is therefore exactly $2a-1$, attained with no point of $D$ or $W$. All block-top, near and transversal statements persist, and erasing the internal seed edges again gives the comparison. This is a probabilistic existence proof with no finite search or assumed random outcome.
