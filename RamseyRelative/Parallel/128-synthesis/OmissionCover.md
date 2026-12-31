# One omission cover for overlapping requests

The [eligible pool ceiling](PoolOrder.md) already follows from order. Here we look for the selections witnessing failure of a price. The result applies to **all small subrows at once** inside any one safe row. They may overlap arbitrarily. It gives a common exceptional set of order the inverse Ramsey scale, even for requests of more than one point.

## 1. The price uses the unspent bill

Use a maximum-order graph at cap $C$ as in [DistanceRecovery](DistanceRecovery.md). Delete any $k$ vertices and call the induced graph $H$. Safety excludes triangles and bare edges, recomputed in $H$. Fix any safe $A$ in $H$. List its isolated vertices as singleton blockers and its induced edges as pair blockers. For a safe $U$ write $d(U)=C-|U|$. Say $U$ answers $J\subseteq A$ if $U\cap J$ contains no listed blocker. Keep this one list throughout. For independent $A$ this means omission of all of $J$.

Put
$$
 p=\min_{U\text{ answers }A}d(U),\quad
 b=\min\{i\ge1:M(i)-2i>k-p\},\quad L=128q^2 b,
$$
where $q\ge1$ is any integer and $M(i)$ is triangle-free Ramsey order. Attaching $p$ independent sites seeing $A$ gives $p\le k$. The minimum exists by [Ramsey growth](RankLoss.md).

**Theorem.** There are a set $E\subseteq A$ and nonnegative weights $\lambda_U$ on actual safe selections of $H$ such that
$$
 |E|<2qL,\qquad \sum_U\lambda_U d(U)<2L^q,\qquad
 \sum_{U\text{ answers }J}\lambda_U\ge1
 \quad( J\subseteq A-E,\ 1\le |J|\le q).                         \tag{1}
$$
One may use only selections of deficit below $4L^q$ by doubling the cost bound. Indeed the discarded mass is less than half. In particular every such $J$ has a simultaneous answer. For any distribution of requests off $E$ each of positive minimum deficit, some one selection answers a fraction at least $d(U)/(2L^q)$ with $d(U)>0$, by averaging the original cover.

For fixed $q$, writing $s=k-p$, the exception count is $O_q(1+\sqrt{s\log(s+2)})$ and the cost is $O_q((1+s\log(s+2))^{q/2})$. A single full-row answer always costs $p$. The new bound improves this when the unspent bill is sufficiently small. In particular if $p=k$, outside constantly many points **one bounded-cost cover works for every request of bounded size**, uniformly in $C$. This statement allows different selections for different requests.

## 2. A weighted grouping lemma

Give nonempty sets of size at most $q$ weights $w_J\ge0$. If
$$
       \sum_{J\ni v}w_J\le L^{q-1}\quad\text{for each }v,\qquad
       \sum_Jw_J\ge L^q,
$$
there exist $b$ pairwise disjoint bins of vertices each containing sets of total weight at least one.

Pad short sets to size $q$ with private points. This preserves the load bound. In the current family let $D(S)$ be total weight containing $S$. Process sizes $i=q,q-1,\ldots,1$. At size $i$ seek $2b$ disjoint sets $S$ with $D(S)\ge L^{q-i}$. If unsuccessful take a maximal such disjoint list and discard all edges meeting its union. The load bound shows that over the whole process we discard at most
$$
             2b\sum_{i=1}^q i L^{q-1}\le L^q/16.
$$
All bounds from failed larger sizes persist. If every size fails use $2b$ empty seeds at size zero, with remaining total at least $L^q/2$.

At a successful size $i=q$ the seeds themselves suffice. Otherwise put one seed in each of $2b$ bins. Fix one seed $S$ and write $r=q-i$. Disregard edges through it meeting other seeds. The remaining weight $D$ through it satisfies
$$
 D\ge L^r/2-2bq L^{r-1}\ge L^r/4,
$$
using the failed next size. Assign every unseeded vertex independently and uniformly to the bins. The weight $X$ through $S$ contained in its bin has mean $\mu=D/(2b)^r>2$. For two residual $r$-sets $P,Q$ the joint inclusion probability divided by the product is $(2b)^{|P\cap Q|}$. Expand this as a sum over subsets of the intersection. For fixed $P$ and nonempty $T\subseteq P$, the weight through $S\cup T$ is at most $L^{r-|T|}$. Consequently
$$
 \frac{\operatorname{Var}X}{\mu^2}
 \le\frac1D\sum_{t=1}^r\binom rt(2b-1)^t L^{r-t}
 \le4(e^{2bq/L}-1)<1/8.
$$
Here $2bq/L\le1/64$. Thus each bin fails with probability below half by Chebyshev. Some assignment succeeds in at least $b$ bins. Removing padding preserves the result.

## 3. From the bins to Ramsey order

Maximize $\sum w_J$ subject to the point loads of Section 2 and
$$
                    \sum_{J\text{ answered by }U}w_J\le d(U)
                    \qquad(U\text{ safe in }H).                    \tag{2}
$$
If the optimum reaches $L^q$, take the bins. Every $U$ answers at most $d(U)$ whole bins by (2), since answering passes to subsets and the nonempty requests in different bins are distinct. In particular $b\le p$.

Use [the slot construction](ReturnSlots.md) with these bins. Reserve $b$ independent labels in a triangle-free extremizer of order $M(b)$ and independence number $b$ (otherwise one more isolate fits). Install the other vertices with their induced edges. Each sees the union of bins indexed by its neighbouring labels. Also install $p-b$ separate independent sites seeing $A$, with no edges to the first sites.

All rows are safe. Adjacent sites have disjoint rows, so site edges are bare, no old bare edge gains support and no four-clique arises. A selected site forces the old part to answer its row, even if trimming created extra isolates. If a full-row site occurs, at most $p$ sites occur and the old deficit is at least $p$. Otherwise the selected sites form an independent set of size at most the number of labels they see, by adjoining the unseen labels. The old selection answers that many bins. This proves cap preservation. The gain over $H$ is $p+M(b)-2b>k$, impossible.

Thus the optimum is below $L^q$. Finite linear programming duality gives weights $z_v,\rho_U\ge0$ with
$$
  L^{q-1}\sum_v z_v+\sum_U d(U)\rho_U<L^q,\qquad
  \sum_{v\in J}z_v+\sum_{U\text{ answers }J}\rho_U\ge1
$$
for every request. Take $E=\{v:z_v\ge1/(2q)\}$ and $\lambda=2\rho$. This proves (1). The hierarchy of seed tests is what keeps the exceptional set linear in $b$ despite overlaps.

## 4. Scope

For $A=N_H(x)$ the full price equals the minimum deficit through $x$, since a compatible selection can insert $x$ if missing. Thus the result tests all small collections of bare neighbours and link edges together at a vertex near the deficit ceiling. For individual small requests one can always drop the requested points from a maximum. The useful assertion is the total cost of a common cover.

**Arbitrary blocks.** Partition $A$ in advance into any disjoint blocks. Apply the entire proof with blocks as points and answer a request by answering the union of its blocks in the original list. Bins still give disjoint rows. Thus (1) holds with $E$ counting blocks, even for blocks of unbounded order. For example among disjoint blocks, join two if answering both costs at least $2L^2$ at $q=2$. All these edges have a common vertex cover of size below $4L$. More generally even when every pair has a cheap answer, any probability law on surviving pairs of positive price must admit the efficiency bound in Section 1.

The scale restriction is real for this argument. If $p\le 2L^q$, using a single selection answering $A$ already gives the cost bound up to equality. Nothing here forces an opening with small enough $k-p$ or rules out diffuse shallow answers. This is a paper proof. [Checks](omission_cover.py) test the grouping calculation and the marked-row slot construction.
