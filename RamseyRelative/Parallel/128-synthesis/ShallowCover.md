# One deficit budget across incompatible rows

[OmissionCover](OmissionCover.md) uses the price of one large safe row. There need not be such a row containing the desired requests. We give a different bound using the cost of **fractionally covering the requests by groups that can be merged**. It works even when every individual price is one.

## 1. Statement

Take a graph of maximum order at cap $C$ as in [DistanceRecovery](DistanceRecovery.md), delete any $k$ vertices and use the intrinsic remainder $H$. A safe set avoids triangles and bare edges. Let $d(U)=C-|U|$ for safe $U$ in $H$. Consider any finite list of safe rows $R_i$ in $H$. A safe selection answers $i$ if it avoids all isolates of $H[R_i]$ and takes no edge of $H[R_i]$. Put
$$
                     p_i=\min_{U\text{ answers }i}d(U).
$$
Keep the same conflicts for the entire list. For a neighbourhood row $N_H(x)$ this price equals the deficit through $x$, by insertion. For an independent row, answering means missing it entirely.

Call a group $D$ admissible if its rows are pairwise disjoint, their union is safe, and each isolate of a row remains isolated in the union. These tests pass to subgroups. Use any fractional cover
$$
             a_D\ge0,\qquad\sum_{D\ni i}a_D\ge p_i,\qquad
             \xi=\sum_D a_D
$$
on admissible groups. This allows arbitrarily overlapping groups and no compatibility between different groups. Zero-price requests can always be answered at zero cost. Suppose some $p_i>0$, so $\xi\ge1$.

Write $M(t)$ for triangle-free Ramsey order, $M(0)=0$. Define
$$
 F(k,r)=\max\left\{\sum_{j=1}^r t_j:\ t_j\ge0\text{ integers},\quad
                    \sum_{j=1}^r(M(t_j)-t_j)\le k\right\}.
$$
**Theorem.** One family of weights $\lambda_U\ge0$ answers all requests, with
$$
 \sum_{U\text{ answers }i}\lambda_U\ge1\quad(\text{all }i),\qquad
 \boxed{\quad\sum_U d(U)\lambda_U
 \le\inf_{r\ge1}\frac{2F(k,r)+r}{1-(1-1/\xi)^r} .\quad}             \tag{1}
$$
Here $r$ is integral. In particular the cost is
$$
        O\!\left(\xi+\sqrt{k\xi\log(2+k/\xi)}\right).               \tag{2}
$$
There are no exceptional requests. A top of $H$ can answer any number of zero-price requests it happens to satisfy. Different tops are allowed in this same cover.

For example, if all prices are at most one and the rows can be partitioned into $h$ admissible groups, use $\xi\le h$. For $1\ll h\ll k$ the bound is $o(k)$, even when each group is large. Applying the one-group estimate separately would pay $O(h\sqrt{k\log(2+k)})$. The improvement comes from sharing the order budget among all groups. There is no lower bound on any full-union price in this argument.

## 2. The simultaneous order test

By finite linear programming duality the minimum cost on the left of (1) equals the maximum $W=\sum_i w_i$ subject to
$$
          w_i\ge0,\qquad \sum_{i\text{ answered by }U} w_i\le d(U)
                       \quad(U\text{ safe in }H).                   \tag{3}
$$
Both sides are feasible since the empty selection answers everything. Each $w_i\le p_i$. For $p_i>0$ split $i$ into $p_i$ positions of weight $w_i/p_i\le1$. Ignore the other indices.

Choose **any** disjoint groups of positions, each projecting injectively to an admissible group. In each group pack positions greedily into bins, closing one as soon as it weighs at least one. If the group weighs $m_j$ and produces $t_j$ complete bins, then $m_j<2t_j+1$. We claim
$$
                         \sum_j(M(t_j)-t_j)\le k.                    \tag{4}
$$

For each group independently reserve $t_j$ independent labels in a triangle-free extremizer of order $M(t_j)$, one per complete bin. Such labels exist since otherwise an isolate could be added. Install its nonlabels as sites with their induced edges. Attach each site to the union of all rows in its neighbouring bins. There are no edges between the different site graphs.

Admissibility makes the old neighbourhood of each site safe, so no old bare edge gains support and no four-clique uses only one site. Adjacent sites see disjoint rows by triangle-freeness on the labels and disjointness within a group. Hence site edges are bare, no four-clique occurs, and each isolate in a requested row seen by a site has a bare contact to that site. These facts persist when a different site graph uses some of the very same points.

In any output-safe selection the old part $U$ is safe in $H$. The selected sites in group $j$ are independent and number at most the number of bins they see, since all unseen labels can join them. Every seen bin is answered in full by $U$. Across the whole installation these bins spend distinct positions of total weight at least their count. Even when a request appears in different groups, its positions together cost at most $w_i$. Thus (3) pays for all selected sites at once. The output has cap at most $C$, proving (4) by maximum order.

## 3. Using the fractional cover

At each step let $W'$ be the remaining position weight. For each $D$ choose one remaining position for every available $i\in D$. The $a_D$-weighted sum of the resulting group weights is at least $W'$, since each available $i$ contributes at least $p_i(w_i/p_i)$ to that sum. Some group therefore weighs at least $W'/\xi$. Remove it and repeat, allowing empty groups after exhaustion.

After $r$ steps these disjoint groups weigh at least $W(1-(1-1/\xi)^r)$. By (4) they weigh less than $2F(k,r)+r$. Duality proves (1). One can also use the actual bin counts or the actual remaining position weights in this argument.

For (2) take $r=\lceil\xi\rceil$. By [Ramsey growth](RankLoss.md) and $M(t)\ge2t$, the function $M(t)-t$ dominates a positive constant times $t^2/\log(2+t)$ for positive integers. Also $\sum t_j\le k$. Cauchy–Schwarz on the positive terms and concavity of the logarithm give
$$
     (\sum_j t_j)^2\le O(k)\sum_j\log(2+t_j)
                      \le O(kr\log(2+k/r)).
$$
This proves the estimate without assumptions on successive Ramsey differences.

## 4. Back to the eligible pool

Let $X$ be a pool in this same $H$ with the linear price
$$
                      |U\cap X|\le d(U)\quad(U\text{ safe}).
$$
Use the rows $N_H(x)$ for $x\in X$ and write $B$ for the right side of (1). Each price is at least one. For each $U$ let $Y_U$ consist of the outsiders $x\in X-U$ individually insertable into $U$. Exactly $|U\cap X|+|Y_U|$ rows are answered.

On $Y_U$ keep the original bare edges of $H$ and all pairs making a triangle with a point of $U$. For every triangle inside $Y_U$ choose any one of its edges to keep. Call the resulting graph $J$. No choices are needed for conflicts using just one outsider, by individual insertion.

**Alternative.** If $|X|>(1+\gamma)B$ for $\gamma\ge0$, one actual safe $U$ with $d=d(U)>0$ satisfies, for **every** such projection $J$,
$$
       |Y_U|>d-|U\cap X|+\gamma d,\qquad
       2\alpha(J)\le d-|U\cap X|,\qquad
       |Y_U|-2\alpha(J)>\gamma d.                                   \tag{5}
$$
Indeed the first inequality follows by summing the cover over all requests. No zero-deficit selection answers even one. Every independent set $I$ of any projection can be added simultaneously. Apply the linear price to $U\cup I$ to get $|U\cap X|+|I|\le d-|I|$. This proves the rest.

In particular every projection has fractional chromatic number greater than $2(1+\gamma)$, by the ratio of order to independence number. Making it bipartite requires deleting more than $\gamma d$ vertices, since a remaining larger shore would otherwise violate (5). Thus even a maximal packing of vertex-disjoint odd cycles uses more than $\gamma d$ vertices in total. One long cycle can account for the entire bound. There is a projection-free version too. The outsiders cannot be partitioned into two separately insertable sets even after at most $\gamma d$ omissions, by the same two price inequalities.

This gives an improvement on the $|X|\le M(k)$ screen of [PoolOrder](PoolOrder.md) when $\xi=o(k)$ and the simultaneous obstruction is absent, yielding $|X|=o(k)$ at $\gamma=0$ as $k$ grows. The low group cost matters. For example a common neighbour of every pair of labels forces each admissible group to have size at most one. The theorem does not assert a small $\xi$ for arbitrary pools.

## 5. A test with only unit prices

Use $h$ groups of $t$ disjoint four-vertex paths $a_i b_i c_i d_i$, with $i$ indexing paths. Join $a_i$ to $d_j$ whenever the group of $i$ precedes the group of $j$. This graph is bipartite, with all $a_i,c_i$ on the same shore. Its safe rank is $C=2ht$ by the paths and that shore.

Take the row $\{a_i,d_i\}$ on each path. Both individual endpoints can be missed at deficit zero by using one of the two shores. Answering the row loses at least one vertex on its path. For **any** prescribed subset of paths this lower bound is attained simultaneously by taking just $b_i$ on them and $a_i,c_i$ elsewhere. Thus every price is one, the cover cost is exactly $ht$ by (3) with all weights one, and the minimum $\xi$ is $h$ since no two rows of different groups can merge. No single safe row contains the requests of two groups.

In fact the unit positions here give $t$ bins per group directly, so the installation gains $h(M(t)-t)$ vertices. The separate best group gives only $M(t)-t$. The example tests the simultaneous calculation below extremal order. Its simple path structure also permits other reductions.

**Remaining obstruction.** For unit prices a family with at most $D$ answers in every selection of positive deficit, after ignoring zero-price requests, has size at most $D$ times (1), by summing coverage. More generally (3) charges the actual simultaneous answer patterns. A first failure can still escape through large fractional group cost or through many answers concentrated on cheap selections. We have no proof that a deletion forces either quantity low enough for a contradiction. This is a paper theorem. [Finite checks](shallow_cover.py) exercise the common installation, the path family and the fractional grouping step.
