# Ramsey recovery from a safe set of pivots

One can generate the groups in [CoverAnchors](CoverAnchors.md) from **any safe set** $P$ in the original graph, subject to a joint binary feasibility test. A triangle with two pivots needs one owner of its tip. Ownership may be shared between separate auxiliary graphs. This allows adjacent pivots in the same Ramsey graph and returns across different graphs in the same selection.

## 1. Generating the groups

Take a four-clique-free graph $G$ of order $n$ at safe cap $C$. A safe set contains no triangle or bare edge, where bare means without a common neighbour. Take a safe $P$ of size $p$, delete it and a further set $X$ outside it, and put $H=G-(P\cup X)$. Divide $P$ into discarded vertices $D$, unconditional returns $U$ and nonempty blocks $B_1,\ldots,B_m$. Put $A=P-D$. All sets are fixed before the output is built.

Use Boolean variables $z_{iv}$ for $i\in A$, $v\in V(H)\cap N_G(i)$, meaning $v$ is in row $R_i$. Set missing variables and all variables at $U$ to false. Impose the following positive requirements.

* For each original bare $iv$ with $i\in A$ and $v\in H$, require $z_{iv}$.
* For each triangle $ivw$ with $i\in A$ and $v,w\in H$, require $z_{iv}\lor z_{iw}$ **only if** $vw$ has a tip in $H$.
* For each triangle $ijv$ with $i,j\in A$ and $v\in H$, require $z_{iv}\lor z_{jv}$.

Within each block require the rows to be disjoint and their union to be independent in $H$. Forbid two variables together if they use the same exterior vertex at different pivots of that block, or adjacent exterior vertices anywhere in that block, including in a single row. These are binary negative clauses. No such restrictions run between blocks.

**Exact scope.** The positive clauses say exactly that for every intrinsic safe $S$ in $H$ one can return
$$
                  I(S)=\{i\in A:R_i\cap S=\varnothing\}
$$
simultaneously in $G$. Indeed an original forbidden clique in $S\cup I(S)$ must cross. A selected exterior edge has a tip in $H$, so every possible crossing violates one of the clauses. Conversely a failed positive clause supplies $S$ consisting of its exterior vertex or its supported exterior pair. This also proves necessity if rows initially allow nonneighbours, which can then be removed. The negative clauses certify the installation and need not be necessary for other designs.

In particular $|S|+|I(S)|\le C$. This produces group credit using the original witnesses. There is no need to find transversal groups by searching the maximum family. The requirement to return all missed pivots can be stronger than the rank inequality alone.

## 2. One order comparison

Write $b_j=|B_j|$, $u=|U|$, and $g(b)=M(b)-2b$, where $M(b)$ is the largest triangle-free order with independence number at most $b$. The function $g$ is nonnegative by disjoint edges.

**Theorem.** A satisfying assignment gives order and cap
$$
           n-|X|-|D|-u+\sum_j g(b_j),\qquad C-u.                  \tag{1}
$$
For each block choose a triangle-free extremizer at $b_j$ and reserve an independent set of size $b_j$, indexed by the block. Such a set exists since otherwise an isolated vertex could be added. Install its other $M(b_j)-b_j$ vertices with their induced edges. Each installed vertex sees in $H$ exactly the union of the rows of its neighbouring reserved vertices. Use no edges between blocks.

The new edges are bare. Rows within a block have independent union, and adjacent sites use disjoint rows by triangle-freeness and disjointness within that block. Hence there is no four-clique and the old part $S$ of a safe selection is intrinsically safe in $H$. The selected sites of block $j$ extend in its auxiliary graph by all anchors whose rows meet $S$. Their number is thus at most $|B_j\cap I(S)|$. Summing and returning $I(S)$ proves the cap. This is where a single assignment to the two-pivot clauses is needed across all blocks.

In a [maximum-order least failure](DistanceRecovery.md) set $B(0)=0$ and $B(u)=n-M(C-u)$ for $u>0$. Necessarily
$$
     \boxed{\quad |X|+|D|\ \ge\ B(u)-u+\sum_j g(b_j).\quad}        \tag{2}
$$
If $u=0$, marks were minimized at maximum order, and $P\cup X$ touches a mark, the inequality is strict. All marks of the output lie on surviving original edges already marked in $G$. For $u>0$ only smaller-cap comparison is used.

## 3. A restriction for every safe pool

First solve with singleton blocks outside $U$. For **each** solution draw a graph $K$ on $A-U$, joining two pivots if their rows are disjoint with independent union. Every clique partition of $K$ is available simultaneously in (2). Thus with $k=|X|+|D|+u-B(u)$,
$$
               \nu(K)\le k,\qquad M(\omega(K))-2\omega(K)\le k.
$$
Use a matching and singleton blocks for the first inequality ($M(2)\ge5$), one clique and singletons for the second. Put $M(0)=0$. Removing at most $2k$ pivots leaves rows that pairwise intersect or have an edge between them. This last set can depend on the solution.

There is a stronger conclusion for **every** maximum-order graph, without minimizing marks. If $X=D=U=\varnothing$, then for every safe pool either the singleton system fails or **every pair of rows clashes in every solution**. In particular take any two adjacent pivots forming a marked edge. Their common tips can be split between them. In every simultaneous cover of their original bare neighbours and still-supported exterior link edges by two disjoint independent rows that also assigns each common tip, there must be an exterior edge between the rows. If there were none a pentagon would gain one point. An edge between the pivots itself creates no row clash.

## 4. An automatic choice with no charge for shared tips

Here is an assignment bound needing no satisfiability hypothesis. Fix any independent $I\subseteq P$, any $U\subseteq I$ and put $J=I-U$. On $V(G)-P$ take the following list.

* Include the exterior pair of every triangle with **exactly one** pivot.
* Include as singletons all original bare neighbours of $U$ and all points bare-adjacent to at least two pivots of $J$.
* Include every edge between original bare neighbours of distinct pivots of $J$.

If $\rho$ is the minimum transversal size of this list, then
$$
              \boxed{\quad \rho\ge B(|U|)-|U|+g(|J|).\quad}         \tag{3}
$$
At zero unconditional returns the inequality is strict under the mark condition of (2). To prove it delete a minimum transversal. Use just the surviving original bare neighbours for each pivot of $J$, as one block if nonempty. These rows are independent individually since two adjacent neighbours cannot be bare neighbours, and disjoint and mutually anticomplete by payment. Put every pivot of $P-I$ in its own singleton block with **all** its surviving exterior neighbours. Each of these rows is independent by the first item. Every two-pivot triangle has a pivot outside $I$, which owns its tip even if many other singleton blocks also need it. This proves (3) with $D$ empty.

For example if $P$ has no incident bare edge, the same graph of one-pivot exterior pairs must have vertex cover number at least $B(\alpha(G[P]))-\alpha(G[P])$ by taking $U=I$ maximum independent in $G[P]$. No tips of triangles internal to two pivots enter this bill in their capacity as shared tips. Replacing the first item by supported pairs alone would not justify independence of the singleton rows.

## 5. Size separation on actual graphs

Let $Q$ be any triangle-free graph on $p$ pivots. Give each pivot a private leaf and every edge its own new tip adjacent just to its ends. Keep the edges of $Q$. All exterior vertices are independent, $P=V(Q)$ is safe and the graph is four-clique-free. Its cap is exactly $p+|E(Q)|$, since each leaf pair contributes at most one and the exterior attains the bound. Removing even all pivots drops no rank.

Assign each leaf to its pivot and each tip arbitrarily to one end. A single block gains $M(p)-2p$. In contrast, if the **total opened pivot set** must be independent inside the designated $P$, the sum of the block gains at zero additional deletion is at most $M(\alpha(Q))-2\alpha(Q)$ by disjoint union and monotonicity of $g$. This separation has unbounded ratio even against $M(\alpha(Q))$. Take $Q$ of order $p=M(a)$ and independence number $a$. Then $M(a)=p$ while $M(p)/p$ tends to infinity by the [elementary construction](ReturnSlots.md#2-a-recovery-theorem). This comparison is for one application of (1) on the designated pool.

To see why blocks matter, replace the private tips by one common tip joined to all pivots of a matching of $s\ge2$ edges, retaining the leaves. The tip must be owned by a vertex cover of the matching. A single block is impossible. Use $s$ blocks, assigning the tip to one end per edge, putting one owner and all $s$ nonowners together, and leaving the other owners singleton. This gains $g(s+1)$. Again the exterior attains the cap.

These controls have order at most twice their cap. They exhibit a difference between constructions, not a first failure. The unresolved issue is to force a profitable assignment at Ramsey order. In particular an arbitrary safe pool may have incompatible one-pivot clauses even after the other pivots have been removed. [Checks](safe_pivot_blocks.py) verify the return equivalence on actual selections, the common-tip obstruction, and output ranks.
