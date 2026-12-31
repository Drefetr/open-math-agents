# Adding the prices of overlapping rows

The common set in [SharedRows](SharedRows.md) can be replaced by arbitrary intersections. The shared points may have edges to each other and to private contacts. In particular they can be the ends of actual triangle blockers. We count groups of contacts by the cost of covering their blockers, which can be much smaller than their order.

The change in the proof is that **only one used row needs to be restored**. It can depend on the entire set of selected sites. This permits uneven prices and different overlap patterns in the same installation.

## 1. Statement

Let $H$ be four-clique-free at safe cap $C$. Safety excludes triangles and bare edges. Use $r\ge2$ safe rows $A_i$ of $H$. A blocker of row $i$ is a singleton isolate or an edge of $H[A_i]$. Choose any subfamily of these blockers for each row and put
$$
 d_i=C-\max\{|U|: U\text{ safe in }H,\ U\text{ contains no chosen blocker of row }i\}.
$$
Take positive integers $p_i\le d_i$, and set $p=\min_i p_i$. Partition the points occurring in at least two rows into groups $B$. Use one partition for all rows. Require that no chosen blocker meets two different groups. One can always leave out crossing edges when computing the price. In particular a loss of at most the vertex cover number of the omitted edges suffices, by removing a cover from any newly admitted selection. For each $i,B$ let $c_{iB}$ be the minimum number of vertices hitting all chosen blockers of row $i$ that meet $B$. The hitting vertices can lie outside $B$. Fix an integer $L\ge1$ bounding every $c_{iB}$.

**Theorem.** There is an absolute constant $K$ such that if
$$
         p\ge K\big(r^2\log^2(2+r)+L^2\log^4(2+L)\big),\qquad
         \sum_B c_{iB}\le p\quad\text{for every }i,                \tag{1}
$$
then one can add $\sum_i p_i$ vertices to $H$ at cap $C$. All edges between added vertices are bare. The added mark count is at most $\sum_i p_i g_i$, where $g_i$ counts nonisolates of $H[A_i]$. For independent rows with at most $p$ shared points apiece use singleton groups and $L=1$. There is no common-core requirement.

In a maximum-order first failure $G$ at the least failing cap $C$, choose minimum marks at order $L(C)>M(C)$ as in [DistanceRecovery](DistanceRecovery.md). After **any** $k$ deletions take $H$ to be the induced remainder, recomputing its conflicts. Then
$$
                     \sum_i p_i\le k,                             \tag{2}
$$
strictly if the stated mark bound is below the marks lost. A point appearing in only one row is called private. Private points from different rows may be adjacent.

## 2. A triangle-free graph with two expansion properties

Write $R=\max(r,\lceil L\log p\rceil)$, $h=\lfloor p/(64R)\rfloor$. For $K$ sufficiently large there exists a triangle-free graph $F$ on $p$ indices satisfying
$$
\begin{aligned}
 |N(S)|&\ge 32R|S| &&(1\le |S|\le h),\\
 |V(F)-N(S)|&<h &&(|S|\ge h).
\end{aligned}                                                       \tag{3}
$$
Here $N$ is the union of open neighbourhoods and can meet $S$. The second condition includes pairs of overlapping sets.

**Proof.** Choose edges independently with probability $\rho=8192R\log(p)/p$. We may assume $h\ge 2$, $h-1\ge p/(128R)$ and $p\rho^2\le 1/100$. Indeed $p/(R^2\log^2 p)$ can be made uniformly large under (1), using the two terms separately and the fact that both $p/\log^2 p$ and $p/\log^4 p$ eventually increase.

Condition on absence of all triangles. For any family of $e$ specified edges, the conditional probability that all are absent is at most
$$
                         \exp(-\rho e/2).                          \tag{4}
$$
To see this, any triangle has probability at most $2\rho^3$ conditional on avoidance of any other triangles. Induct on the number avoided. Split off those sharing an edge with the given triangle, at most $3p$. The rest are independent of the event in question. Conditional on avoiding the rest, the probability of avoiding the split-off list is at least $(1-2\rho^3)^{3p}\ge1/2$ by the chain rule and induction (if the list is empty use independence directly). This proves the assertion. For the empty-edge event split off at most $ep$ triangles in the same way, giving the bound
$(1-\rho)^e(1-2\rho^3)^{-ep}\le\exp(-\rho e/2)$.

For failure of the first line of (3) at size $s$, choose $S$ and a set of $32Rs$ indices containing all its neighbours. At least $sp/3$ edges to the complement of their union must be absent. The sum of the bounds $p^{(1+32R)s}\exp(-\rho sp/6)$ tends to zero. For the second line take two $h$-sets without an edge between them. At least $h(h-1)/2$ different edges are absent even with overlap. The bound $p^{2h}\exp(-\rho h(h-1)/4)$ tends to zero too. This proves (3).

## 3. Assigning the shared contacts once

Give each group one independent uniform index of $F$. For each row pad its list of groups (one entry per unit of cost, with entries of the same group kept together) to $p$ with private unit dummy groups, also indexed independently. There is a common assignment such that for every row

* each index receives at most $8R$ entries of its padded list,
* for $1\le |S|\le h$, at least $2R|S|$ entries have index in $N(S)$.

Indeed each count $X$ is a sum of independent indicators weighted by numbers in $[0,L]$. For $\mu=\mathbb E X$ and any real $t$, convexity on $[0,1]$ and independence give
$\mathbb E\exp(tX/L)\le\exp((e^t-1)\mu/L)$.
For one index $\mu=1$, so $t=1$ bounds the upper tail by $\exp((e-1-8R)/L)$. Sum over $rp$ choices. In the second test $\mu\ge32Rs$ at size $s$. Taking $t=-1$ bounds the lower tail by $\exp(-16Rs/L)$. Sum over at most $rp^s$ choices per size. Both sums tend to zero. Independence between different rows is unnecessary.

## 4. Choosing which row to restore

For each $i$ use $p_i$ new sites of colour $i$, distributed as equally as possible over the $p$ indices. Join sites of different colours at adjacent indices. Each site sees every private point of its row, and sees the points of its row in group $B$ exactly when its index is adjacent to the index of $B$.

A site edge has no common old neighbour, since such a point would be shared and its index would complete a triangle. A common site neighbour is excluded in the same way. Each site's old neighbours are contained in its safe row. Thus no four-clique is created, old bare edges stay bare, and the mark bound holds.

Take a safe selection with $j>0$ sites, and write $S_i$ for the indices of its selected sites of colour $i$. Different colours have no edge of $F$ between their index sets. Write $u_i$ for the total cost of groups of row $i$ outside $N(S_i)$. We claim some used colour satisfies
$$
                            j+u_i\le p_i .                          \tag{5}
$$

* If every $|S_i|\le h$, choose a colour with the most selected sites. Then $j\le 2r(p_i/p)|S_i|$ by rounding block sizes up. By the padded-list test $u_i\le p-2R|S_i|$. Now $2r|S_i|\le p$, so (5) follows.
* Otherwise take $|S_i|>h$ and put $Z=V(F)-N(S_i)$. Every other used index belongs to $Z$, with $|Z|<h$. Put $b=\max_{S_l\ne\varnothing}p_l$. If $b\ge4p_i$, then $j\le p_i+2rbh/p\le b/4+b/32$. Use a colour of price $b$, for which $u_l\le p\le b/4$.
* In the remaining case the other colours use at most $8r(p_i/p)|Z|$ sites in total. Colour $i$ misses every index in $N(Z)$, hence misses at least $16R(p_i/p)|Z|$ sites by (3) and rounding down. Since $u_i\le8R|Z|$, (5) holds for $i$. When $Z$ is empty the same conclusion is immediate.

Let $U$ be the old part of this selection. Any chosen blocker of row $i$ inside $U$ must meet an unseen group. Otherwise a selected site of colour $i$ sees the whole blocker, since its shared points, if any, belong to a **single group** and private points are always visible. A singleton would give a bare contact, and a pair a triangle. Thus by removing at most $u_i$ points from $U$ we eliminate all chosen blockers. The remaining selection has size at most $C-p_i$. By (5), $|U|+j\le C$.

The single-group rule matters. With two shared ends $a,b$ of a marked edge, two sites may see just $a$ and just $b$ respectively. If those contacts are themselves marked through private neighbours, the four points can be safe even though the union of the site neighbourhoods sees both ends. The [checks](overlap_prices.py) include this case.

## 5. Consequences and a control

For arbitrary centres $x_i$ take $A_i=N_H(x_i)$ and all blockers. Then $d_i$ is exactly the deficit through $x_i$, since a compatible set can insert $x_i$. Partition shared points into components of the union of the link edges with both ends shared. The theorem applies directly with the component cover costs. Alternatively split components and subtract the row-specific cover cost of crossing edges from the prices. This gives a test on the original links at the same opening, including contacts that take part in triangles.

For independent rows of price at least $p$ with $rp>k$ and $p$ as in (1) at $L=1$, **every** $r$ rows have a member with more than $p$ shared points. This restriction counts different points, regardless of how many rows use each one. For example, consider a family of $n\ge r$ such rows with point frequencies $f_v$. For every $r\le t\le n$ a uniform sample of $t$ rows gives
$$
  \sum_v f_v\left(1-\frac{\binom{n-f_v}{t-1}}{\binom{n-1}{t-1}}\right)
     \ \ge\ \frac{n(t-r+1)(p+1)}{t} .
$$
Indeed while at least $r$ rows remain, remove a row with at least $p+1$ distinct points in the union of the others. These incidences were shared in the original sample. Take expectations conditional on each incidence being sampled.

There is also a deterministic concentration statement. Fewer than $2r$ rows have a union meeting every remaining row in more than $p/2$ points. Otherwise successively choose $2r$ rows meeting the earlier union in at most $p/2$ points each. For this sample the sum of multiplicities minus one over points present is at most $(2r-1)p/2$. Each removal above decreases that sum by at least $p+1$, impossible for $r+1$ removals. Both consequences hold also when $rp=k$ if a mark was lost.

**Unbounded shared links at zero vertex deficit.** Arrange $r\ge4$ colours on a cycle. For each cycle edge $ij$ take $p/2$ disjoint modules, with $p$ even and sufficiently large. Each module has an edge $wz$, an independent set of $t\ge2$ common tips, and two paths $z-u_i-y_i$ and $z-u_j-y_j$, with no other edges. Its safe rank is $t+3$. Indeed the fan contributes at most $t+1$ and each path beyond $z$ contributes at most one. All tips with $w$ and either choice on each arm attain the bound, as do all tips with $z,y_i,y_j$. Every vertex is in a maximum.

In this module rows $i,j$ each use the shared star consisting of $w$ and the tips, plus their own private $y$. All other rows miss the module. The star is safe and each edge has actual tip $z$. Compatibility costs exactly one rank in the module. A maximum using $w$ takes a star edge, and one using $z$ must take both leaves. Dropping the appropriate leaf from the latter suffices. Hence each row has price $p$ at the sum cap. Each shared star is a single group of cost one at either incident row. The construction adds $rp$ sites although each row has $(t+1)p$ shared points and the common intersection is empty. The site contacts to the stars can be marked.

This is a below-order control for the mechanism. It supplies no evidence that first failures attain these prices. The unresolved step is to force a high total price with affordable shared groups, or to exploit the concentration that prevents it. The argument is a paper proof.
