# Recovering several rows with a common set of contacts

After a deletion all surviving vertices might still belong to maxima. Instead of requiring a deficit through a vertex, measure the deficit when a set $W$ is avoided and a row outside $W$ must also be compatible. Different rows can use the **same** avoidance requirement. We can add the sum of their prices without deleting $W$ or subtracting its size. The construction uses a triangle-free graph selected by the Ramsey order function.

## 1. Statement

Let $H$ be four-clique-free with safe rank at most $C$. Safety excludes bare edges and triangles. Choose $r\ge2$ pairwise disjoint sets $R_i$ outside $W$ with each $R_i$ safe in $H$. Require $W$ independent and anticomplete to every $R_i$. Edges inside the $R_i$ are allowed. Call a selection compatible with $R_i$ if it misses the isolates of $H[R_i]$ and contains no edge of $H[R_i]$.

Use any positive integral prices
$$
 p_i\le C-\max\{|U|:U\text{ safe in }H,\ U\cap W=\varnothing,\quad
                         U\text{ compatible with }R_i\}.             \tag{1}
$$
All ranks use the conflicts of $H$, even on points outside $W$.

There is an integer $m=m(r)$, obtained in Section 2, such that for $p=\min_i p_i$ the conditions
$$
                   p\ge m,\qquad |W|\le p+\lfloor p/m\rfloor          \tag{2}
$$
suffice to add $\sum_i p_i$ vertices at cap $C$. Write $R_i$ for a petal and $W\cup R_i$ for its full row. For independent full rows all new contacts are bare. For general rows the added marks number at most $\sum_i p_i c_i$, where $c_i$ counts nonisolates in $H[W\cup R_i]$.

In a [maximum-order first failure](DistanceRecovery.md) with $H$ obtained by deleting $k$ vertices this forces
$$
                         \sum_i p_i\le k .                           \tag{3}
$$
If the sum equals $k$, actual added marks must at least equal the marks lost on deletion, by minimum markedness. Thus for independent full rows and any deletion losing a mark the inequality is strict. This works for any opening, with no assumption on individual vertex deficits. Section 5 gives a family where they are all zero.

## 2. Getting the auxiliary graph from Ramsey order

Write $M(d)$ for the greatest triangle-free order at independence at most $d$. Choose a strict record of $M(d)-(2r+1)d$ above its value at zero. Such records exist by the [Ramsey growth used in RankLoss](RankLoss.md). In a triangle-free extremizer at that record, every nonempty independent $I$ satisfies
$$
                  |N(I)|>2r|I| .
$$
Indeed the graph off its closed neighbourhood has independence at most $d-|I|$ and order at most $M(d-|I|)$. Now take any connected component $F$ of the extremizer, retaining the inequality. Set $m=|F|$. The usual $M(d)=\Theta(d^2/\log(2+d))$ allows $d=O(r\log(2+r))$ by taking the first positive value, hence $m=O(r^2\log(2+r))$.

Fix an order of $V(F)$. Distribute $b\ge m$ points cyclically in that order, obtaining block sizes $w_b(v)$ nondecreasing in $b$ at every index. Put $q_b=\lfloor b/m\rfloor$. The property used below is
$$
         w_b(N(I))-r w_b(I)\ge q_b                                  \tag{4}
$$
for every nonempty independent $I$ and every $b$ among the $p_i$. Here weights on sets are sums. Indeed $q_b\le w_b(v)\le 2q_b$. Any connected triangle-free $F$ meeting (4) for the required sizes works. For prices all divisible by $m$ it suffices to have $|N(I)|>r|I|$.

## 3. The installation

Use colour zero for the original points of $W$, and colour $i$ for $p_i$ new sites attached to all of $R_i$. Place colour $i$ in blocks indexed by $F$ with sizes $w_{p_i}$. Place colour zero within the capacities $w_p$, allowing a total of at most $q_p$ additional points over those capacities, possible by (2).

Between distinct colours join points whenever their indices are adjacent in $F$. Make no other additions. In particular all old edges remain, including those within the rows.

Edges between new sites are bare. A common old neighbour would have to lie in $W$ by disjointness and would give a triangle of indices. A third new point would also give a triangle of indices. Each new site's old neighbours form a subset of its safe full row. Thus no four-clique or new old mark arises, and the asserted mark bound holds.

**Counting colours.** In any safe selection using sites let $b$ be the largest price of a used site colour. Count its selected sites of all colours together with its selected points of $W$. At adjacent indices any two occupied colours must be identical, since different site colours give bare edges. A contact between a site and colour zero is bare as well, by independence of $W$, anticompleteness to the petals and the same triangle-of-indices test. Hence the count is at most $b$.

Indeed let $I$ be the indices with at least two colours present. They are independent and their neighbours empty. Each occupied block contributes at most $w_b$ per colour apart from the total excess $q_p$ in colour zero. For $I\ne\varnothing$ the count is at most
$$
                   b+r w_b(I)-w_b(N(I))+q_p\le b .
$$
If every index has at most one colour and some index is empty, the missing block pays $q_b\ge q_p$. If all indices are occupied, connectedness forces a constant colour, necessarily a site colour.

Now the old part outside $W$ is safe in $H$ and compatible with each used $R_i$. Its isolates remain bare contacts to the corresponding sites, and any selected row edge would form a triangle. By (1) this part has size at most $C-b$. Adding the counted points proves the theorem.

## 4. Finding a common obstruction to many rows

Fix $W$ as above and a threshold $p\ge m(r)$ satisfying (2) and $rp>k$. Consider **all** safe petals of size at most $s$ anticomplete to $W$ attaining (1) at price $p$. Their matching number is less than $r$, so a single set of at most $(r-1)s$ points outside $W$ meets every one. Indeed the empty petal cannot qualify, since we could repeat it $r$ times. Take the union of a maximal disjoint family. The same statement holds at $rp=k$ for independent petals if a mark was lost.

For fixed $W$ this forces a compatible selection of size greater than $C-p$ avoiding $W$ for **every** safe petal of size at most $s$ away from this common set and anticomplete to $W$. The selection may depend on the petal. With $|W|\le p$ the result applies for $p$ at least a sufficiently large constant times $(k^2\log(2+k))^{1/3}$, by taking $r=\max(2,\lfloor k/p\rfloor+1)$ and using the bound on $m(r)$, for $k\ge1$.

**Which rows can matter at Ramsey order?** Put $B_j=L(C)-M(C-j)$ for $1\le j\le C$. In each $R_i$ take the isolates and a minimum vertex cover of its nontrivial components, of total size $u_i$. Removing these points and $W$ leaves intrinsic rank at most $C-p_i$ by (1). Hence
$$
                   u_i\ge B_{p_i}-k-|W| .
$$
In particular at the displayed scale for $p$ with $|W|\le p$ and $k$ growing, each qualifying petal must already cost $\Omega(p^2/\log(2+p))$ points by $B_p\ge M(p)$. For smaller petals the direct deletion price suffices. The common-set bound is of interest for larger rows.

**Conditional vertex version.** For vertices $x_i$ outside $W$ at distance at least three from it and pairwise at distance at least three, take $R_i=N_H(x_i)$. Then (1) uses exactly the deficit through $x_i$ subject to avoiding $W$. A compatible selection can take $x_i$ if missing, and a selection through it is compatible. Thus the conditional deficits at least $p$ in this distance range obey (3) even if the unconditional ones vanish. In particular when $rp>k$, fewer than $r$ radius-two balls centred on such vertices cover them all, by maximal packing. This assertion uses distances in $H$.

## 5. Why common avoidance matters

For each of $p$ disjoint modules take two independent shores of size $r+1$, with all crossing edges except those from one left point $w$ to $r$ designated right points $y_1,\ldots,y_r$. This graph is triangle-free. Each shore is maximum, and a mixed independent set uses only $w$ and designated points. Thus $C=(r+1)p$ and every vertex lies in a maximum.

Take $W$ to be all $w$ and $R_i$ all $y_i$. Avoiding $W$ alone or all petals alone costs zero ranks. Avoiding $W\cup R_i$ costs exactly $p$, since each shore loses one point and no mixed choice remains. The construction adds $rp$ sites when $p\ge m(r)$.

For comparison, among pairwise disjoint rows inside this same contact set the sum of individual avoidance prices is at most $p$. A module contributes nothing to a row missing its $w$, and at most one to any row by taking the rest of the left shore. Thus the factor $r$ over that disjoint calculation is unbounded. The control is below Ramsey order and does not exclude other recoveries.

The open point is existence of useful common avoidance prices in the original extremal graph. Neither small individual deficits nor a large family of maxima guarantees them. This is a symbolic paper argument. [Checks](shared_rows.py) verify the colour count, the contact rules and the control.
