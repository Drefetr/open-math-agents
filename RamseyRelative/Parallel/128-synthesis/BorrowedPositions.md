# Using a template position only when an exterior return is unavailable

The threshold $M(h)$ in [OpeningOrder §4](OpeningOrder.md#4-how-many-labels-must-actually-participate) applies to fixed rows. We can accommodate **up to $h$ extra participating labels** when each has an appropriate exterior vertex. The exterior can still have full rank $C$. No common deficit on all exterior selections, dense common core or avoidance of a prescribed maximum is needed.

The construction combines [matched sites](MatchedContacts.md) with a count of labels in *excess selections only*. A virtual position need not pass its row. We prove this using a safe selection in the actual intermediate graph before any template edges were installed.

## 1. The parameter to optimize

Let $G$ be four-clique-free of cap $C$. A safe set contains no bare edge or triangle. At the same order take a four-clique-free intermediate graph $J$ with $\lambda>0$ fewer marked edges than $G$. Its safe rank may be too high. Choose an independent set $U$ of labels in $J$ and put $H=J-U$, $R_i=N_J(i)$ for $i\in U$. Assume
$$
          T\text{ safe in }J,\quad |T|>C
          \quad\Longrightarrow\quad |T\cap U|\ge h+1.                 \tag{1}
$$
If $J$ already works, stop. Otherwise one may take the smallest intersection over safe $(C+1)$-sets, minus one, for $h$. This allows optimizing $U$ and $h$ jointly. In what follows $h\ge1$.

For example use exactly the installed graph of [GuardedRestoration §1](GuardedRestoration.md) satisfying its genuine-maximum test. Let $S$ be the part of $T$ outside the original independent pool $I$. At most $|O(S)|$ selected roots are original answers, so more than $d(S)$ selected roots pass while originally blocked. Take the union $U$ of all size-$(d(S)+1)$ groups of such gainers over live traces and $h$ the least contributing $d(S)$. This proves (1) with $h\ge1$. Roots outside $U$ stay in $H$. No assumption about disjointness of their rows is needed.

## 2. Simultaneous extension

Write $U=A\sqcup E$. Put a triangle-free graph $Q$ with independence at most $h$ on $A$, joining only disjoint rows. Assign to each $i\in E$ a distinct $y_i\in A$ so that the assigned positions are independent in $Q$. Require $R_i$ disjoint from $R_k$ for $k\in N_Q(y_i)$. Let $R=\bigcup_{k\in U}R_k$.

For each extra label $i$ choose a distinct $x_i$ in $H-R$. Require the chosen vertices independent in $H$. With $D_i=N_H(x_i)$ require
$$
 \begin{split}
 &D_i\text{ disjoint and anticomplete to }R_i\text{ in }H,\\
 &D_i\cap\bigcup_{k\in N_Q[y_i]}R_k=\varnothing .                    \tag{2}
 \end{split}
$$
Let $\mu_H(x)$ be the number of edges at $x$ in triangles **of $H$**.

**Theorem.** There is a four-clique-free output on the same vertices with safe rank at most $C$ and exactly
$$
                |{\rm marks}(G)|-\lambda+\sum_{i\in E}\mu_H(x_i)     \tag{3}
$$
marks. In particular a minimum-marked $G$ at its order and cap forbids every such choice with sum below $\lambda$.

Keep $J$. Add the edges of $Q$, the pairs $x_i y_i$, and from each extra $i$ all contacts to $D_i\cup N_Q(y_i)$. These are new contacts, with no changes to the old rows.

**Support check.** The graph on $U$ is triangle-free since each extra sees an independent neighbourhood and extras are mutually nonadjacent. Adjacent labels have disjoint augmented rows. For core edges this follows from original disjointness on the edge and $x_i\notin R$. For extra-to-core edges use (2) and independence of the $x_i$. Thus all edges on $U$ are bare. In a core row the added point $x_i$ is isolated by (2), so $x_i y_i$ is bare. In an extra row the old and new parts have no edges between them. The only new triangles have form $iuv$ with $uv$ inside $D_i$, already tipped by $x_i$. Each enlarged row is triangle-free. This proves four-clique exclusion, preservation of every old bare edge and the exact mark count (3).

**Decoding.** Start with any safe output selection. For each selected extra $i$ with $x_i$ absent, exchange $i$ for $x_i$. The resulting set $T$ is safe in $J$. Indeed no $x_i$ sees a label in $J$. A bare obstruction at $x_i$ in $J$ would be a bare contact at $i$ in the output, since its other endpoint is isolated inside $D_i$ and has no neighbour in $R_i$. A triangle obstruction would have formed a triangle at $i$. Independence of the $x_i$ makes all exchanges simultaneous. Old conflicts elsewhere persist.

Map every remaining selected extra to $y_i$, keeping the selected core labels fixed. The position $y_i$ is vacant by the bare edge $x_i y_i$ and its neighbours are absent by the bare contacts at $i$. Thus this is an injection of $T\cap U$ into an independent set of $Q$. It proves $|T\cap U|\le h$. We never insert $y_i$ in $T$. In particular its old row can be blocked. Now (1) proves the claim.

## 3. A Ramsey screen with local candidate lists

Suppose the rows on $U$ are pairwise disjoint and $|U|=M(h)+p$ with $1\le p\le h$. Choose **any** $p$ extras. An extremal $Q$ on the rest has independence exactly $h$ (otherwise append an isolated vertex). Use any independent $p$ positions in it. For each extra form the list in (2), restricting to $H-R$ and to $\mu_H(x)\le b_i$, where the nonnegative integers $b_i$ sum to less than $\lambda$.

In a minimum-marked example, for **every** such choice the lists have no independent system of distinct representatives. In particular for every ordering of the extras there is an index $j$ whose list has size at most
$$
                        (j-1)(1+\Delta(H)).                         \tag{4}
$$
Otherwise choose greedily, excluding closed neighbourhoods of earlier choices. A common list of size greater than $M(p-1)$ also suffices if it induces a triangle-free graph, by the Ramsey definition. For general lists one can also use the actual closed neighbourhood unions. In particular with just one extra, every candidate satisfying (2) must already cost the entire lost mark budget. If $\lambda>\Delta(H)$ this forces the list before any mark filter to be empty.

There is a useful version allowing the template to be permuted. For $x\in H-R$ define $B(x)=\{k\in U:N_H(x)\cap R_k\ne\varnothing\}$. With one extra $i$ and pairwise disjoint rows, it suffices that $x$ costs less than $\lambda$, has distance at least three in $H$ from $R_i$, and
$$
                   |B(x)|\le M(h)-1-\delta(Q).
$$
Place a minimum-degree vertex of $Q$ at the borrowed position and put the bad labels outside its closed neighbourhood. Hence at a first failure any such cheap distant vertex must see through its neighbours at least $M(h)-\delta(Q)\ge M(h)-h$ different rows. This uses only the freedom to permute the template. For $h=1$ the bound can be weak.

**Simultaneous permutation.** More generally fix independent representatives outside $R$ meeting the first line of (2) and the total mark budget. Before naming the core positions let $P_i$ be the closed neighbourhood of the position assigned to extra $i$, and let $B_i=B(x_i)\cap A$. The forbidden label-position pairs are exactly
$$
                         \bigcup_{i\in E} B_i\times P_i .
$$
At minimum markedness these rectangles cover some $K\times L$ with $|K|+|L|\ge M(h)+1$. Indeed otherwise the complementary relation admits a perfect matching by Hall, supplying the missing second line of (2). Conversely such a rectangle precludes this permutation. In particular, writing
$$
       a=\max_{k\in A}\left|\bigcup_{i:k\in B_i}P_i\right|,
       \qquad b=\max_{t\in V(Q)}\left|\bigcup_{i:t\in P_i}B_i\right|,
$$
we must have $a+b>M(h)$. This puts restrictions on both physical reuse of rows by different representatives and overlap in the template. For example if each core row meets at most $s$ of the $D_i$, every $D_i$ meets at most $r$ core rows and every position lies in at most $t$ of the $P_i$, the choice succeeds whenever
$$
                       s(h+1)+tr\le M(h).
$$
This holds uniformly for all $p\le h$ when $s,r$ are bounded and $h$ is sufficiently large, since $t\le h$ and $M(h)/h$ diverges by [Ramsey growth](RankLoss.md). Only the two physical bounds need be controlled in that regime.

### Guard overlaps are allowed

In [GuardedRestoration](GuardedRestoration.md) the *installed* rows can overlap even when the original ones are disjoint. The same choice works with sparse overlaps. Let $D$ be the graph on core labels joining intersecting rows, with maximum degree $d$. Enlarge the forbidden relation above by
$$
          \bigcup_{i\in E}
          \{k\in A:R_i\cap R_k\ne\varnothing\}\times (P_i-\{y_i\}),
$$
where $y_i$ now denotes the assigned position before naming. Recompute $a,b$ as maximum row and column sizes of this enlarged relation. A sufficient condition for the simultaneous placement is
$$
                      a+b+2d\Delta(Q)+1<M(h).                        \tag{5}
$$

Indeed minimize the number of forbidden placements plus edges of $D$ mapped to edges of $Q$. If positive, take a label $u$ in a violation and swap its position with that of $v$. At most $a+b$ partners cause a forbidden placement at either new position. At most $d\Delta(Q)$ partners put $u$ next to a stationary neighbour in $D$, by counting positions adjacent to the images of its neighbours. At most $\Delta(Q)d$ partners put $v$ next to a stationary neighbour, by counting labels conflicting with those currently next to the position of $u$. If targeting an edge violation exclude its other endpoint as well. The identity swap is already excluded by the targeted violation. A surviving swap creates no violation with stationary labels, and the adjacency of the swapped pair is unchanged. The targeted violation disappears, a contradiction.

Thus for bounded $d$, bounded counts $s,r$ above and bounded numbers of extra-to-core row intersections at each label on either side, large $h$ always permits placement **once the independent representatives satisfying the first line of (2) and the mark budget are supplied**. Indeed the added forbidden degrees are $O(h)$ and $\Delta(Q)\le h$. All counts use the very same rows. This removes disjointness as a separate requirement in that regime.

## 4. Full exterior rank and sharp failure of the old test

Take $h\ge1$, $1\le p\le h$, $m=M(h)+p$. Use $m$ independent roots and two independent banks $A_0,B_0$ of orders $m,m-h$ with all bare edges between banks. Give each root $i$ a distinct bare neighbour $a_i$ in $A_0$. At each $i$ add four private vertices $u_i,v_i,t_i,l_i$ with triangles $iu_iv_i,t_iu_iv_i$ and the leaf edge $t_i l_i$. There are no other edges. This is four-clique-free.

Each private block excluding its root contributes at most three, attained by $u_i,v_i,l_i$. Including its root still gives at most three since at most one of $u_i,v_i$ and at most one of $t_i,l_i$ can accompany it. Thus $C=4m$, attained with the whole first bank and no roots. In $J$ keep just $R_i=\{a_i\}$ at each root. The edges $u_iv_i$ retain their private tips. The exterior still has rank $C$ and $\lambda=2m$.

Without a point of $B_0$, each selected root excludes its own $a_i$, so there is no excess. With a point of $B_0$ at most $4m-h$ exterior points occur. This proves (1) for all roots as $U$. Moreover the full second bank and all private triples $u_i,v_i,l_i$ pass every installed row and block every original root. Hence **every** triangle-free graph on the $m$ labels alone fails, since it admits $h+1$ independent labels. The deficit here is exactly $h$.

Choose the $p$ leaves belonging to the extras as the $x_i$. They meet (2) and cost zero. Section 2 gives a same-order strict reduction across the whole family. The leaves have degree one, so the family is a control below extremality. The theorem does not guarantee the cheap distant representatives in a first failure.

[Checks](borrowed_positions.py) verify the support and decoding rules, including a positive marked cost and a blocked virtual position, and the two-bank calculation.
