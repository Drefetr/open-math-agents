# Pricing simultaneous returns by physical blockers

[SwitchJoins](SwitchJoins.md) can require deleting many points just to make one link bipartite. Here a single physical point can request **many** targets. The construction tolerates arbitrary chromatic number, shared links on either side and different eligibility lists. It supplies the missing simultaneous array in [PooledJoins §2](PooledJoins.md) under a local degree bound independent of multiplicity. No independence estimate from a preprint is required.

## 1. The input and a finite guarantee

Work in a four-clique-free graph $G$ of safe rank $C$. Safety excludes triangles and bare edges (edges with no common neighbour). Open $m\ge1$ sources and $s$ targets whose union is originally safe. Require the targets alone to be independent. Delete also $Y$ and call the induced remainder $R$. Use $B_j$ for the neighbours of target $j$ in $R$. A source blocker is an originally bare neighbour singleton in $R$ or an edge of its remaining link. For each source choose a subset of its neighbours meeting all its blockers, for example the full link. Also include in each source subset every remaining common neighbour of that source and any other opened pivot. These subsets need not be independent. Their union is $U$ of size $N$. There is no bound on how many subsets contain the same point. If $U$ is empty all sources return directly.

Allow actions $(v,j)$ for $v\in U$ at distance at least three in $R$ from $B_j$. An action adds every edge from $v$ to $B_j$. One may restrict these lists. Suppose each point has at least $a>m$ allowed targets. Construct a conflict graph on actions. For distinct $(v,j),(w,k)$ join them if

* $v\in B_k$ or $w\in B_j$,
* $vw$ is an edge and $B_j\cap B_k\ne\varnothing$, or
* $v=w$ and there is an edge between $B_j$ and $B_k$.

Write $D$ for its maximum degree. A sufficient condition to drop $m$ ranks in **one** output is
$$
 \boxed{\quad a-m\ \ge\ 8(D+1)\left[\log(2N)+\log\frac{2a}{a-m}\right].\quad}       \tag{1}
$$
All logarithms are natural. Thus at maximum order $n=L(C)$ at the least failing cap, with $M(i)$ the maximum triangle-free order at independence at most $i$, (1) forces
$$
                 m+s+|Y|\ \ge\ n-M(C-m).                            \tag{2}
$$
The comparison is at the full drop even if no individual join is affordable. In particular, for fixed $\delta>0$, $s=a=\lceil(1+\delta)m\rceil$ works whenever $(D+1)\log(2N)=o(m)$. The target links need not be mutually separated if the resulting conflicts fit the bound.

## 2. What must occur simultaneously

For an independent action family let $J(W)$ be the targets it assigns to at least one member of $W\subseteq U$. Put $d(W)=\min(m,|W|)$. It suffices to have
$$
                  |J(W)|\ge d(W)\qquad(W\subseteq U).               \tag{3}
$$
It suffices to check sets of size at most $m$ by monotonicity. In particular, no Hall requirement is imposed on repeated occurrences of the same physical point.

Install all chosen contacts. Active source points and active target ends are disjoint by the first rule. A triangle using just one new edge is excluded by distance. A triangle with two active source points and two new edges is excluded by the second rule. The remaining new triangles use a source point and an edge within a single assigned target link by the third rule. Such edges were already marked in $G$. There is no new four-clique. For any new edge in one, both other points would have to be target ends adjacent by new edges to its source point. Three pairwise adjacent such ends would have to belong to a single assigned link by the third rule, impossible. Thus every output-safe selection $T$ was originally safe.

Put $W=T\cap U$. Each target in $J(W)$ is free. A selected triggering point forbids every edge in its assigned link by a triangle. Its contacts to originally bare neighbours of that target are bare since those neighbours are isolated there and the third rule prevents interference.
**Two comparisons in the same original graph.** Keep $T$ and add all $|J(W)|$ free targets. Alternatively discard $W$, then add those targets and **all** $m$ sources. The discarded points hit every firing source blocker, including when one point accounts for many sources. Targets alone are independent. When returning sources too, a triangle with two returned pivots and one surviving point would use a source and hence a discarded common neighbour. Safety of the opened union handles all internal constraints. Consequently
$$
 C-|T|\ \ge\ |J(W)|+\max(0,m-|W|).
$$
This proves (2) under (3). A uniform shortfall at most $b<m$ gives drop $m-b$. The second comparison can change the selection and need not be a literal extension.

There is also a stronger deterministic version. Let $c_T$ be the minimum number of points of $T$ and source labels meeting all sets $\{i\}\cup E$ for source blockers $E\subseteq T$ at $i$, **together with** the sets of two opened pivots and a selected common neighbour, omitting any target label from these sets. Discard the chosen physical points and omit the chosen source labels. The same argument gives $C-|T|\ge |J(W)|+m-c_T$. In particular $c_T$ is at most $d(W)$ and, when the opened union is independent, at most the number of blocked sources. Thus one test includes the undisturbed return of [PooledJoins](PooledJoins.md) and mixtures of both methods.

## 3. A joint avoidance estimate

On any finite action conflict graph sample an independent set with probability proportional to the product of positive activities $\lambda_i$ on its members. For every collection $Q$ of actions,
$$
 \Pr(\text{miss }Q)\le\exp\left(-\sum_{i\in Q}\rho_i\right),\qquad
 \rho_i=\log\left(1+\lambda_i\big/\prod_{u\sim i}(1+\lambda_u)\right).       \tag{4}
$$
Indeed conditioning on earlier misses deletes those vertices. In the remaining graph the weight of sets avoiding $i$ is at most the weight on deleting its closed neighbourhood times the displayed neighbour product, by forgetting all neighbours. Sets using $i$ have exactly $\lambda_i$ times that same residual weight. Multiply the conditional bounds. At common activity $1/(D+1)$ the product is at most $e$, so $\rho_i\ge\rho=1/(4(D+1))$ by $\log(1+t)\ge t/(1+t)$.

Fix nonempty $W$ of size $k$. Let $r_j$ sum the $\rho_i$ for actions from $W$ to $j$. For every $\theta>0$,
$$
 \Pr(|J(W)|<d(W))\le
 e^{\theta(d(W)-1)}\prod_{j=1}^s
       [e^{-\theta}+(1-e^{-\theta})e^{-r_j}].                       \tag{5}
$$
Expand the product for $\mathbb E e^{-\theta |J(W)|}$ with the miss indicator replacing $e^{-r_j}$. All coefficients are nonnegative and every joint miss is bounded by (4). Apply Markov's inequality. This does not assume independence across targets. Summing (5) below one, even with separate parameters for each $W$, is a weighted sufficient test.

For (1) keep exactly $a$ options per point and replace all rates by $\rho$. Then $\sum_j r_j=ak\rho$ and $0\le r_j\le k\rho$. The logarithm of a bracket is convex in $r_j$, so its chord on this interval bounds it above. The product is at most the bracket at $u=k\rho$ raised to $a$. Put $L=\log(2a/(a-m))$ and $\theta=u+L$. The log bracket at $u$ is
$$
       -u+\log(1+e^{-L}(1-e^{-u}))\le -(1-e^{-L})u .
$$
Using $d(W)\le m$ on the $u$ term and $d(W)\le k$ on the $L$ term, the log probability in (5) is at most
$$
         -\tfrac12(a-m)k\rho+kL\le-k\log(2N).
$$
Summing over $k=1,\dots,N$ gives strictly less than one by $\binom Nk\le N^k$. This proves (1).

## 4. An exact drop where counting blocked labels fails

Take a triangle-free graph $F$ on $N$ points without isolates, with independence number $\alpha$ and $m=N-\alpha>0$. Give it $m$ independent sources and one spare tip all complete to $F$, with no edges among them. Give the spare a bare leaf. Add $m$ separate target-leaf edges. Use all $F$ points for each source subset and the individual target leaves as the $B_j$.

The graph is four-clique-free and its cap is $C=N+1+m$. Without the spare or a source all of $F$ and the spare leaf can be taken. With the spare or a source only an independent subset of $F$ can occur, and the sources, spare and spare leaf together contribute at most $m+1$. Both bounds are attained. After opening, before installation, the cap is still $C$ since the spare supports every edge of $F$.

Match any $m$ distinct points of $F$ to distinct target leaves by actions. Each installed edge is bare. The output has rank exactly $N+1=C-m$ by these disjoint edges, the spare-leaf edge and the selection of all of $F$ with the spare leaf. This uses the mixed test. Indeed if $T$ contains an edge of $F$, all $m$ sources are blocked. For the mixed test choose the unmatched $\alpha$ points to be a maximum independent set. Discard the selected matched points. This clears every source blocker and costs exactly $|J(W)|$. Equivalently take only the matched points for each source subset and apply (3). The matching alone gives the rank bound for any unmatched set. The sufficient array bound (1) is unnecessary here.

Take $F$ to be any positive number of disjoint pentagons. Even allowing **all** legal action families, requiring $m$ distinct target returns on each repeated edge is impossible at $s=m$. Each target would need an independent subset meeting every edge, forcing bipartiteness. Each single edge of $F$ really can occur in an output-safe selection by itself, since it retains the spare tip. More quantitatively each target meets at most four edges per pentagon through its independent set. Thus the undisturbed repeated-blocker requirement needs $s\ge5m/4$. Discarding selected points in the comparison avoids this linear extra cost. The control is below failure order.

The unresolved issue is finding a sufficiently cheap physical opening with enough eligible actions and small enough conflicts in an actual first failure. The [finite checks](physical_hall.py) exercise the simultaneous installation, joint miss bounds and overlapping lists.
