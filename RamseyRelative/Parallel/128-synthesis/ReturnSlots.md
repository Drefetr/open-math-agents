# Recovering sites from simultaneous row losses

**Result.** A single independent contact row with loss $u$ can sometimes pay for far more than $2u$ sites. The extra information is how its loss splits over disjoint subrows. With no initial slack, $b$ compatible units of loss give at least
$$
                      u+M(b)-2b
$$
sites. This uses one fixed output graph. The independent selections can draw on different, overlapping sets of returns. A matching number measures the exact splitting obstruction in a family of connected marked examples. It can be strictly smaller than the loss even when every maximum is known.

This continues [Forced shores](ForcedShores.md). All general arguments are paper proofs. The [local checks](return_slots.py) use only standard Python.

## 1. Which requirements actually cost a site?

Let $G$ be a finite simple $K_4$-free graph at safe cap $C$. Open $P$, with $p=|P|$, touching a marked edge. Put $H=G-P$ with witnesses recomputed once. A safe selection contains neither a bare edge nor a triangle. Write $a$ for the maximum safe size in $H$, $h=C-a$, and
$$
 L(J)=a-\max\{|T|: T\text{ safe in }H,\ T\cap J=\varnothing\}.
$$
Forbidding contacts does **not** change witnesses. Set $M(c)=R(3,c+1)-1$, $M(0)=0$. A recovery installs a triangle-free site graph with independent contact rows in $H$, disjoint across site edges. All new edges are bare. In a minimum-marked first failure any recovery respecting the cap has strictly fewer than $p$ sites, since trimming excess order cannot restore a lost mark.

For a selected independent set $A$ of sites with union row $J_A$, the exact test is
$$
                       |A|\le h+L(J_A).                         \tag{1}
$$
This is the [simultaneous loss test](ArbitraryOpenings.md) with no boundary left. In particular a requirement may be dropped if every newly missed selection has size at most $C-|A|$. One must check the final union after **all** relaxations.

Here is a way to certify (1) with different returns. For a given $A$ choose a menu of ambient-safe subsets of $P$ of size $|A|$. For every missed $T$ it suffices that some menu member can be adjoined to $T$ in $G$, or that $|T|\le C-|A|$ independently. A return fails precisely on an original bare contact, a tip of a triangle with two returning vertices, or both endpoints of an exterior link edge, as in [§2](ForcedShores.md#2-direct-use-of-a-certificate-support). Thus one need only price selections blocking **every** menu member. This allows the witness to depend on $T$ as well as $A$. No change of installed rows is allowed.

## 2. A recovery theorem

Fix one independent row $I$ with $u=L(I)$. Call pairwise disjoint subrows $B_1,\ldots,B_b\subseteq I$ slots if
$$
 L\left(\bigcup_{i\in D} B_i\right)\ge |D|\qquad(D\subseteq[b]).      \tag{2}
$$
In particular $b\le u$. Equivalently, every $H$-safe $T$ of size $a-d$ misses at most $d$ slots. To prove this, take $D$ to be the missed slots in one direction and observe that every selection avoiding the displayed union misses all of $D$ in the other. At depth zero each slot hits every top. At positive depth the missing slots compete for the **same** deficit.

**Theorem.** The number of recoverable sites is at least
$$
 \boxed{M(h+b)-b+u-b.}                                           \tag{3}
$$

Take one triangle-free graph $Q$ of order $M(h+b)$ and independence number at most $h+b$. It has an independent set of size $h+b$, since otherwise adding an isolated point contradicts maximality. Reserve $b$ of these vertices as labels. Install the rest as sites. A site contacts all of $B_i$ for each adjacent label $i$ in $Q$. Its row is independent. Adjacent sites cannot share a label by triangle-freeness, and different labels have disjoint subrows.

An independent selection $A$ of installed sites sees some set $D(A)$ of labels. It can be extended in $Q$ by all unseen labels, so
$$
              |A|+b-|D(A)|\le h+b.
$$
Now (2) proves (1). In addition install $u-b$ mutually nonadjacent sites with row $I$, without edges to the other sites. If any is selected, the whole selection has size at most $(h+b)+(u-b)=h+u$ and misses all of $I$ on the exterior. This proves (3), also for $b=0$.

**Sharp case.** For $H$ edgeless on $b$ vertices, $I=V(H)$ and $C=b+h$, take singleton slots. Here $u=b$. Every allowed output is triangle-free on the exterior and installed sites together, so it has at most $M(b+h)$ vertices. Thus (3) is exact. For a marked input at $h=0$ and $b\ge3$, start with a triangle with one private leaf at each vertex and $b-3$ additional isolated points. Open the three triangle vertices. The private pairs bound the cap by $b$ and the exterior attains it.

For literal returns at $h=0$, suppose distinct old vertices $q_i$ indexed by slots can be adjoined jointly whenever the corresponding slots are missed. Choose **any** $|A|$ labels of $D(A)$ for a selection of the $Q$ sites. These returns may overlap across different selections. More generally only (2) is needed. For a particular $Q$ it even suffices to test $L(\bigcup_{i\in D}B_i)\ge \max_{A:D(A)=D}|A|-h$ on realised patterns, provided $u\ge b$. This can discard further requirements. The extra sites with full row use the original loss.

A common required edge forces a bipartition by the chosen endpoint. For a common return of size $u$ this gives at most $2u$ sites when the return alone pays for every independent selection. In (3) no such common edge is imposed. For example $M(4k)\ge13k$ by disjoint copies of the circulant on 13 points with differences $\pm1,\pm5$. No sum of two allowed differences is allowed. Five independent points would have circular gaps at least two summing to 13. The possibilities up to permutation are $(5,2,2,2,2),(4,3,2,2,2),(3,3,3,2,2)$. Each gives a gap of five or consecutive gaps summing to five. Thus for $h=0$, $b=u=4k$ the bound is at least $9k>2u$.

In fact the ratio is unbounded along a sequence. For any fixed integer $s\ge2$, take a random graph on $n$ points with edge probability $n^{-3/4}$. The expected triangle count is at most $n^{3/4}/6$. The expected number of independent $b=\lceil n/s\rceil$ sets is at most $2^n\exp(-n^{-3/4}\binom b2)=o(1)$. With positive probability fewer than $n/2$ triangles occur and no such independent set occurs, by the union bound and Markov's inequality. Delete one point per triangle. Hence $M(b)>n/2$, and $s$ was arbitrary. This argument concerns the auxiliary triangle-free graph only.

## 3. Finding slots and pricing failure

Write $r=|I|$ and $t=r-u\ge0$. Every safe $T$ of size $a-d$ has at least $u-d$ points in $I$, by removing $I$ from $T$. Thus it omits at most $t+d$ points there. Split off
$$
                   b_0=\left\lfloor\frac r{t+1}\right\rfloor
$$
disjoint blocks of size $t+1$. Missing $j\ge1$ blocks costs at least $j(t+1)-t\ge j$. This gives (3) with $b_0$ from a single measured loss, without any returns table.

For a stronger certificate define $f(J)=L(J)$ on subsets of $I$. It is increasing and rises by at most one per point, by heredity. Start with $I$ and remove redundant points while keeping $u$ fixed before applying the size bound. Alternatively, form the hypergraph of inclusion-minimal positive-loss subrows. Disjointness is necessary for distinct slots, but a matching still has to pass the depth tests in (2). For a proposed packing, a single safe $T$ missing more than $a-|T|$ slots certifies failure. Slots need not themselves be inclusion-minimal.

In a first failure, for **every** opening and row as above, writing $b$ for the largest number of slots gives
$$
 \boxed{p\ge 1+M(h+b)+u-2b,\qquad
 p+r\ge 1+M(C)-M(C-h-u)\quad(h+u>0).}                      \tag{4}
$$
The first inequality is (3). For the second delete $P\cup I$. Intrinsic safe size is at most $C-h-u$ because further deletion can only remove witnesses. Use the smaller-cap comparison on what remains. These prices apply to the same opening and contacts. For example if $p\le M(h+b)+u-2b$, no such slot packing can exist in a first failure even if deleting the full row is expensive.

## 4. A distance restriction after arbitrary deletions

Let $X$ be any deletion set and $H_0=G-X$. Choose $b$ vertices $q_i$ in $H_0$ at pairwise distance at least four (infinite distance allowed), each with **bipartite link in $H_0$**. Suppose $X\cup\{q_i:1\le i\le b\}$ touches a mark of $G$. Then in a first failure
$$
                      \boxed{|X|\ge 1+M(b)-2b.}                    \tag{5}
$$

Indeed open $P=X\cup\{q_i:1\le i\le b\}$. For each $q_i$ use a row of all its isolated link points and one shore of each nontrivial component in $H_0$. The rows are independent, disjoint and mutually anticomplete by distance. Any safe exterior selection missing a collection of these rows can take all corresponding $q_i$ back in $H_0$. Each forbidden set touching one is covered and none touches two. This gives the absolute bound $h+L(\bigcup_{i\in D} B_i)\ge |D|$ even when the relative losses in (2) are smaller because of slack. Use the construction with $Q$ of order $M(b)$ and $b$ reserved labels, without extra sites. Every independent selection sees at least its size in labels, so the $M(b)-b$ sites are paid. They must number fewer than $|X|+b$.

In particular after deleting **any one marked vertex**, all vertices whose remaining links are bipartite lie pairwise within distance three in the remainder, since $M(2)\ge5$ by a pentagon. This includes every vertex on no remaining triangle. The same argument works for any independent set of pivots with simultaneous disjoint, mutually anticomplete covering rows, even at smaller distances.

Equivalently, fix independent pivots in $G$ and delete outside them to hit every odd cycle in their links and the internal vertices of every path of length two or three between distinct pivots (at least one internal point per path). Any such deletion touching a mark together with the pivots must pay (5). For $b=4k$ the circulant already forces at least $5k+1$ deleted points. This prices the union of the obstructions even when the same point resolves many conflicts.

## 5. An exact obstruction in connected marked graphs

Let $L_0$ be any triangle-free graph on $n$ vertices without isolates, with maximum matching size $b\ge2$. For each centre $v$ of $L_0$ add a private leaf $x_v$. Add three further isolated points $w,z_1,z_2$ to form $H$. Use $I=\{x_v:v\in V(L_0)\}$. The exterior is triangle-free. Its rank is $a=n+3$ by the private pairs and the three isolates. For any index set $S$,
$$
                L(\{x_v:v\in S\})=|S|-\alpha(L_0[S])=\tau(L_0[S]).    \tag{6}
$$
Indeed the other pairs contribute at most one each, and on $S$ only independent centres are available. Taking all other leaves and a maximum independent set of these centres attains the bound. Here $\tau$ denotes minimum vertex cover size.

Thus $u=n-\alpha(L_0)$, but the **exact** maximum slot count for $I$ is $\nu(L_0)=b$. Each slot must contain the leaf pair of some edge. Disjoint slots yield a matching. Conversely matched pairs satisfy every depth test since a cover of their union must meet each matched edge. This obstruction already occurs in actual top traces. In general, top tests alone can also overstate compatibility. In a three-vertex star each leaf hits the unique top but the two leaves together cost just one. A second disjoint star can raise total loss to two without fixing that pair.

**Embed this table in one graph.** Index a maximum matching by $1,\dots,b$. Add $P=\{q_1,\ldots,q_b\}$ and join $q_i$ to the two leaves of its matched pair. Add the triangle $q_1q_2w$, join $q_1$ to $z_1$ and every other $q_i$ to $z_2$. These are all additions. The graph is connected because every component of $L_0$ contains a matched edge and all $q_i$ are connected through the triangle and $z_2$. Its only triangle is the indicated one. Opening $P$ recovers exactly $H$. Its original cap is $C=a$ since choosing any $j$ old sites excludes their matched leaf pairs by bare contacts and costs at least $j$ by (6). The exterior top attains $a$.

Every nonempty old return requires $z_1$ or $z_2$ in a literal covering row. Even if different returns are chosen for singletons, adjacent new sites cannot use the same $z$ contact. Hence such a design is bipartite. If relying solely on returns inside $P$, it has at most $2b$ sites. The construction of §2 can ignore **both** $z$ requirements and the triangle tip. Even a missed selection containing all three isolated points has the necessary deficit from (6). For $L_0$ a matching of size $4k$, we get at least $9k$ sites against this $8k$ ceiling. Here $b=u$, and the same family realizes arbitrary amplification by the probabilistic argument in §2.

For a version with literal overlapping returns, omit both $z$ vertices and their edges, take $L_0$ connected, and reserve only matched pairs $2,\ldots,b$ as slots. Each missed subcollection permits adding the corresponding $q_i$ simultaneously, even when $w$ is present, since $q_1$ is absent. The cap is now $n+1$ by the same argument. For instance an even path has a perfect matching of any prescribed size. This version uses actual returns for all selections of the $Q$ sites.

**Same scalar data, different packing.** Take $k$ disjoint copies of either two pentagons or the graph on the ten pairs of a five-set joining disjoint pairs. The latter is triangle-free. Its independence number is four since a pairwise intersecting family of pairs either has a common element or is contained in a triangle. It has a perfect matching by pairing each cyclic pair $\{i,i+1\}$ with $\{i+2,i+4\}$ modulo five. In both examples $r=10k$ and $u=6k$. The slot numbers are $4k$ and $5k$. The maximum slot count can be much smaller than $u$. Indeed $b/u$ approaches one half for graphs with $\alpha(L_0)=o(n)$, by $u\le2b\le n$. Such graphs follow from §2 after removing isolates.

**Why these are not first failures.** Deleting $P$ and the $2b$ matched leaves costs $3b$ and drops the cap by at least $b$. This is paid whenever $4\mid b$, by the circulant construction. For all sizes the whole order is already too small. In the three-isolate version it is $2n+b+3$ at cap $n+3$, and in the other version $2n+b+1$ at cap $n+1$. Both are at most $M(C)$ by disjoint pentagons and, for odd $C$, one extra edge, using $b\le n/2$.

## 6. Scope

Equation (3) is a lower bound for arbitrary openings. Equation (6) is an obstruction to treating all $u$ units as separate slots on the given row. It gives no upper bound on recoveries using other contacts or a different opening. In a first failure the matching obstruction would have to coexist with both prices (4) and the [separator inequalities](CoupledSeparators.md) for the same graph. I do not prove that a sufficiently large packing or a paid deletion must always exist.

**Checks.** The script verifies (6) on a pentagon with private leaves. It also checks the connected four-pair example, including all 32,768 exterior safe selections and the 76 independent choices of the nine installed sites. These checks are separate from the symbolic proofs.
