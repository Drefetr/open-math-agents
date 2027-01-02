# When two matching bounds reduce to direct deletions

There is an exact limit on what two fixed return matchings can buy with ordinary copies. Even with arbitrary integral multiplicities, a winning order comparison would already follow by restricting the original graph to a set identified by **one** of the two tables. Three tables escape the decomposition. We realise the gap with actual conditional returns in one graph.

## 1. From a return to a table

Let $G$ be four-clique-free of safe rank $C$. Original safety forbids its bare edges and triangles. Intrinsic safety in an induced subgraph uses the supports remaining there, hence implies original safety. Fix a common surviving set $U$. A table gives each $x\in U$ a set of neighbouring slots. It is valid if every intrinsically safe $T$ of $G[U]$ can be assigned distinct neighbouring slots. In particular every singleton has a neighbour.

Here is the link to [AdaptiveSeed §1](AdaptiveSeed.md). Take disjoint $Y,B,U$ with $Y\cup B$ originally safe and every intrinsically safe $T$ on $U$ safe with $Y$. Write $\delta(Y)$ for $C$ minus the largest original safe size through $Y$, and $r=C-|Y|-\delta(Y)$. Take integral $h_i,e\ge0$, $a_i=1+h_i$, with
$$
 \delta(Y\cup J)-\delta(Y)\ge h(J)-e\,{\bf1}_{J=B}
 \qquad(J\subseteq B).
$$
Project each original forbidden clique in $Y\cup B\cup U$ meeting both $B,U$ to one crossing pair between them. Fix the projections once, including those of triangles meeting $Y$. Give $i\in B$ exactly $a_i$ slots adjacent to its projected neighbours. Add $r-a(B)+e$ universal slots, nonnegative by taking $J=B$.

For every $J\subseteq B$, deleting its projected neighbours from $T$ allows $J$ to accompany the remainder with $Y$. Thus
$$
 |T|\le r-a(J)+e\,{\bf1}_{J=B}+|N(J)\cap T|.
$$
For $X\subseteq T$ take $J$ to be all anchors missing $X$ in the projection. Applying the bound to $X$ gives Hall's inequality for the table. To retain the full exception rule also use, for each $i\in B$, the table on $B-i$ with $r-a(B-i)$ universal slots and the inherited projection. These are valid by the same proof. Conversely a matching in these tables implies the displayed bounds by counting points outside $N(J)$, using a missing $i$ for proper $J$. The tables may use different $Y,B$ provided each is valid on the same $U$.

## 2. Exact integral optimisation

Fix two valid tables. A set passes if it matches separately in both. For $c\ge0$ integral choose any nonnegative integral multiplicities $w_x$ subject to
$$
                 w(T)\le c\qquad\text{for every passing }T.       \tag{1}
$$
This certifies cap at most $c$ for ordinary independent-class copies with complete adjacency along surviving edges. A safe selection projects to an intrinsically safe set on the positive labels, hence also on $U$. With all weights positive the true cap is the maximum weight of an intrinsically safe set, since all copies of its labels can be taken. Condition (1) can be stronger.

**Theorem.** The largest $\sum_x w_x$ equals the largest total reward of a multiset of the following items of total cost at most $c$.

* A singleton has cost and reward one.
* In either table $i$, take any slot subset $P$. Pay $|P|$ and receive $|X_i(P)|$, where $X_i(P)=\{x:N_i(x)\subseteq P\}$.

Indeed, adding the indicators of the purchased sets gives feasible weights by injectivity in each table. For the reverse, use a circulation with paths
$$
        s\to l\to x^-\to x^+\to r'\to t\to s
$$
for every left and right slot pair $l\in N_1(x),r'\in N_2(x)$. The first, middle and penultimate arcs have capacity one, all others unlimited. Only the middle arc has profit, equal to $w_x$. Integral circulations are simultaneous assignments, so an optimal integral circulation has profit $p\le c$.

Keep forward arcs with spare capacity and reversed used arcs with negated profit. There is no positive residual cycle, since augmenting one unit would improve profit. Let $\pi_v$ be maximum residual walk profit ending at $v$ starting anywhere with zero, finite by cycle removal. Price each original arc $uv$ of profit $b$ at
$$
                         [b+\pi_u-\pi_v]_+ .
$$
Only saturated unit arcs can have positive price. On used arcs the expression inside the brackets is nonnegative by the reverse residual arc. Hence the sum of prices is exactly $p$ by flow conservation. All prices are integral.

Denote the three kinds of prices by $q_l,q_x,q_{r'}$. Summing round each displayed circuit and minimising independently gives
$$
                w_x\le q_x+\min_{l\in N_1(x)}q_l+
                                 \min_{r'\in N_2(x)}q_{r'} .
$$
Buy $q_x$ singletons at $x$ and, separately on each side, the slots of price at least $j$ for every positive integer level $j$ up to the maximum price. The purchased indicators dominate $w$ pointwise at cost $p$. This proves the theorem, also giving a decomposition for prescribed positive weights.

## 3. Ramsey order rules out a gain

At a maximum-order least failure put $F(C)=|G|=L(C)$ and $F(t)=M(t)$ for $0\le t<C$, where $M$ is the maximum triangle-free order at independent cap $t$. These values are superadditive through $C$ by disjoint union and smaller-cap comparison.

If (1) certifies order greater than $F(c)$ for $c\le C$, some item must have reward greater than $F$ of its cost. Singletons cannot, and a cost-$C$ item cannot. Thus **one table alone** supplies $X=X_i(P)$ with
$$
                s(G[X])\le |P|< C,\qquad |X|>M(|P|).
$$
The first bound follows by validity and intrinsic monotonicity. This is already a smaller-cap contradiction by direct deletion. Equivalently, given any proposed overweight installation at this order, some common passing set exceeds its cap budget. It need not be safe.

For any number of tables, even fractional purchases cannot dominate weights of total greater than $F(c)$ at cost at most $c>0$ if every purchased positive cost $t$ satisfies $|X|/t\le F(c)/c$. This holds for costs up to $c$ when $F(c)/c$ is a record among earlier positive ratios. At $c=C$ larger items also satisfy the ratio bound. No monotonicity of Ramsey ratios is assumed.

The two-table conclusion concerns certification by (1) alone. It leaves open extra safety tests on passing sets, selection-dependent projections, and joins between copies. In particular the joined example of AdaptiveSeed uses extra structure.

## 4. Physical realisation beyond two tables

Let $D$ be any triangle-free graph on $U$. Cover its edges by matchings. Each matching partitions $U$ into its edges and leftover singletons. We realise one valid return table per partition, with exactly one slot per part adjacent precisely to that part.

Start with $D$. For every part in every family add a distinct anchor joined to its part. All anchors are independent. Assign the families distinct binary strings of a common length. For each bit put in two selector vertices joined by an edge, with no edges between bits. Join each anchor to the selector opposite its family's bit at every position. Selectors miss $U$. Finally give **every** edge of this base graph a private tip adjacent just to its endpoints. No four-clique occurs. An anchor sees at most an edge in its part and an independent set of selectors with no edges to the part. Tips have degree two.

For family $i$ let $Y_i$ consist of all tips and the selectors spelling its string. With all tips present the base selection must be independent, and this suffices. Thus the only remaining possibilities are in $U$ and the anchors $B_i$ of this family. Every intrinsic safe set on $U$ can accompany $Y_i$, since $G[U]=D$. The part cliques including their anchors bound $r_i$ by the number of parts, attained by all $B_i$. Use $h=e=0$. Each anchor contact is forced in the projection by its private tip in $Y_i$, and other mixed triangles add no new pairs. There are no universal slots. The common passing sets are exactly the independent sets of $D$.

Take any number of disjoint odd cycles of length $2d+1\ge5$. In each cycle alternate two matchings along the first $2d$ edges and put the last edge in a third. Every two tables allow at least $d+1$ vertices per cycle since the retained edges form paths. All three allow exactly $d$. Yet even fractional item purchases covering unit weights cost at least $(2d+1)/2$ per cycle since each slot serves at most two vertices. Half of each edge slot attains this. The gap adds across components.

With unrestricted tables the ratio can be unbounded. Use one matching per edge. On $N$ vertices sample edges independently with probability $N^{-3/4}$. The expected triangle count is $O(N^{3/4})$, and for $m=\lceil N^{7/8}\rceil$ the expected number of independent $m$-sets is at most $N^m\exp(-N^{-3/4}\binom m2)=o(1)$. Hence one can destroy all triangles by deleting $o(N)$ vertices while keeping independence below $m$. The fractional item cost is still at least $|U|/2$.

**Why even this gap cannot pay on its own.** In any family of valid tables, let $D_0$ join two labels whenever that pair fails some table. Each such pair must be intrinsically unsafe on $U$, hence a bare edge of $G[U]$. Thus $D_0$ is triangle-free. If all inclusion-minimal failures are pairs, the passing sets are exactly its independent sets. Blowing up $D_0$ with the proposed weights gives a triangle-free graph of cap at most $c$ by (1), forcing total weight at most $M(c)$ regardless of the number of tables. This includes all tables assigning each label a unique slot. More generally a winning proposal must have an overweight set independent in the graph of **all** bare edges of $G[U]$, by the same blow-up argument. On it some table must have a minimal Hall failure of size at least three. If it has size three, those three vertices form an actual triangle in $G[U]$, since all their pairs are intrinsically safe.

These controls separate certificates only. Their ground graph already gives the independent-set bound and obeys Ramsey order. The remaining issue is to obtain an advantage on an actual extremal ground set where direct deletion cannot pay. The theorem excludes searching for it by optimising ordinary multiplicities against two fixed tables alone.

[Finite checks](two_tables.py) exercise the circulation prices and the physical tables. This is a paper argument.
