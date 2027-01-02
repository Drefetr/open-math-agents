# One blocker per base on a bank of linear total order

The full neighbourhood rows of [ShortRequests](ShortRequests.md) can meet everywhere when the comparison sets occupy a positive fraction of the graph. Instead draw a centre and **keep only one actual blocker per base**, chosen after seeing earlier rows. The new row may use both bare and triangle blockers. We can build a common recovery against a disjoint bank even when the union of its bases meets every pair of centre neighbourhoods.

## Results

Use a four-clique-free graph $G$ of maximum order $n=L(C)$ at a least failing cap $C$, so $n>M(C)$, where $M(b)=R(3,b+1)-1$. A safe selection avoids bare edges (edges without a common neighbour) and triangles in the specified host. We use $\Delta(G)\le C$ by neighbourhood safety and $n=\Theta(C^2/\log C)$ as in [RankLoss](RankLoss.md).

Open any $k$ points to leave $H$. Prescribe disjoint sets $B_i$ in $G$ that are safe **in $G$**, even if the opening meets every one of them, with $a_i=C-|B_i|$. Suppose for fixed $\eta>0$
$$
             N_0=n-k-\sum_i |B_i|-4C\sum_i a_i\ge\eta n.             \tag{1}
$$
In particular a small constant times $C/\log C$ disjoint maxima or sets of bounded deficit are allowed. Take any fixed $0<\lambda<5/8$. For all sufficiently large $C$ the following holds.

If $k\le C^\lambda$, one inclusion-maximal intrinsically safe $T$ in $H$ has
$$
            d=C-|T|<b,\qquad |B_i-T|>d\quad\text{for every }i.       \tag{2}
$$
Equivalently $|B_i\cup T|>C$ for all $i$.
Here $b$ is **least with $M(b)>k$**. In particular $b=O(\sqrt{(k+1)\log(k+2)})$. We can use the exact depth because the complete auxiliary graph lets us choose the template after the rows are packed. The proof uses no independence preprint.

## Finite packing rule

For a centre $x$ outside the bank, a blocker on $B_i$ is an originally bare neighbour singleton or a pair completing an original triangle with $x$. A request is a subset meeting every blocker, so deleting it lets $x$ join the base. By [JointReturns §2](JointReturns.md#2-a-joint-return-bound) discard at most $4Ca_i$ outsiders per base so that fewer than $4s$ remaining outsiders can return together on any request of size $s\ge1$. More precisely this applies to any common set of $s$ omissions. For clarity, include the empty request in that argument as follows.

First remove each individually admissible outsider as a singleton group with zero omissions. While a common set of $s\ge1$ omissions permits a group of $4s$ remaining outsiders to return jointly, remove that group. For total removed order $R$ retain groups independently with probability $1/(2C)$. The expected number retained less the number of edges between retained groups is at least $3R/(8C)$. Remove a point per such edge. All remaining vertices can return together on the union of paid omissions, of expected size at most $R/(8C)$. Hence $R\le4Ca_i$. Thus no empty request remains.

Use a common pool of $N\ge N_0$ remaining outsiders in $H$. At most a constant $K_0$ centres in this pool can be admitted by any one or two specified omissions on any fixed base. Indeed an independent subfamily returns jointly, so the independence number is below eight, and the graph is four-clique-free. A fixed finite Ramsey bound suffices. For $1\le r\le4$ the number of pairs of a pool centre and a minimal request of size $r$ on a fixed base is at most
$$
                       K_r C^{2-1/r}.                               \tag{3}
$$
This is the [local count in ShortRequests](ShortRequests.md#2-a-local-supply-bound-after-one-exclusion) on the full base. Its sampling proof uses only the original safe rank and degrees, not the number of bases or the order of the opening.

Take a triangle-free template $Q$ with $m$ sites and independence number at most $b$. Put an auxiliary graph on the sites containing every template edge, and order the sites with at most $D$ earlier auxiliary neighbours per site. Independently draw a uniform pool centre at each site, with replacement. At each base try to take one blocker disjoint from the points already used there by all earlier auxiliary neighbours. If any base fails, discard the site entirely. Otherwise reserve the union of the chosen blockers as its row, retaining even deleted base points for disjointness accounting. Any deterministic tie rule works. Because the bases are disjoint, each earlier row uses at most two points on the current base.

Write $p=DC/N$. For $q$ bases the probability of discarding any given site is at most
$$
 \boxed{\quad
 \delta=q\left[\frac{K_0D}{N}
       +\frac{p^2}{N}\sum_{r=2}^4 r^2 K_r C^{2-1/r}
       + 8^3 p^3\right].\quad}                                     \tag{4}
$$
Only raw centre draws are independent.

**Proof.** Fix the base and condition on the current centre. Failure means that the union of earlier neighbour payments contains a minimal request.

1. If one earlier payment suffices, first expose the past instead. Each of at most $D$ payments admits at most $K_0$ possible current centres.
2. If two earlier payments suffice but neither alone, there is a minimal request of size two through four and two different points assigned to distinct earlier neighbours. For a specified ordered pair of points the corresponding raw centres must see those points. Summing over the two distinct indices costs at most $p^2$, even when the installed payments depended on the past. Average over the current centre using (3).
3. Otherwise branch from any uncovered blocker of the current centre, taking one of its at most two points in the union. Continue with a blocker avoiding the points chosen so far. Stop at a request or at five points. If a request is reached, covering it needs at least three earlier payments. At five points this is automatic. The binary tree of possible points depends only on the current centre. For any path of length up to five, three distinct payment indices must witness three different points on the path. There are at most $2^5$ leaves and $\binom53$ choices of positions per leaf. For fixed positions the probability is at most $p^3$. This gives the last term.

Sum over bases. No conditioning on the success of earlier sites is needed.

## Recovery and the obstruction

If $m(1-\delta)>k$, some outcome keeps more than $k$ sites. Install their induced template and only the surviving row contacts on $H$. Each row lies in an original neighbourhood, hence induces a triangle-free graph with all its edges originally supported. Adjacent sites have disjoint rows. The result is four-clique-free, template edges stay bare, and no originally bare edge becomes supported. The old part of any safe output selection is intrinsically safe in $H$ provided no new row restores an edge that became bare in $H$. This holds here because each row's centre itself belongs to $H$, whether or not the site was retained.

By maximum order there is a safe output selection larger than $C$. Its old part $T$ has deficit $d<b$ and it uses at least $d+1$ sites. Every such site forces an omission on every base. If a blocker lost a point to the opening, that point already counts as omitted. Otherwise a singleton blocker is isolated in the row by original bareness, and a pair remains a triangle with the new site. Thus $T$ contains no base. When the auxiliary graph is complete, the omissions from different sites are distinct on every base, proving (2). In the complete auxiliary case extend $T$ to an inclusion-maximal safe selection in $H$. The strict union inequality persists. With general auxiliary graphs noncontainment alone need not persist.

For the stated scales, $q=O(C/\log C)$ by (1) and $\sum_i (|B_i|+a_i)=qC$. If $D\le C^{5/8-\xi}$ for fixed $\xi>0$, (4) is
$$
 O_\eta\bigl(D/C+D^2 C^{-5/4}\log^2 C+
                         D^3 C^{-2}\log^2 C\bigr)=o(1).
$$
First draw on $m=2(k+1)$ positions with the complete auxiliary graph, $D<m$. This meets the bound on $D$, and we can keep at least $k+1$ successful positions. **Only now** put any triangle-free template on $k+1$ of them by restricting an extremizer at the least depth $b$. The successful rows are pairwise disjoint, so no template edge was needed during sampling.

## Robustness after the installation

The same row system works for a family of **subsequent deletions**, including ones chosen after seeing the rows. Require the complete auxiliary graph. Keep $l$ sites and their centres. Let $Y$ be any additional old deletion missing all retained centres. If $k+|Y|<l$, then (2) holds in $H-Y$ with the same $b$ and the same bases. A destroyed blocker pays its own omission, and no row restores a newly bare edge because the retained centres still witness the internal edges. One can even delete centres by dropping their sites too. For this last version use distinct centres, which costs at most $m/N$ extra failure probability per draw by rejecting every repeat of an earlier raw draw. Now $k+2|Y|<l$ suffices for arbitrary $Y$.

For example, choose $l>k+2u$ and fix any subset of at most $u$ old points. The same output before these subsequent deletions has an excess avoiding them and every site whose centre they remove. In the complete auxiliary case every such excess violates all the base tests on its old part. Hence no $u$ old points can jointly meet these excesses, even counting a site against its centre.

## Overlaps of growing size

The same conclusion (2) holds for overlapping bases under the following test. Use $|\bigcup_i B_i|$ in place of $\sum_i |B_i|$ in (1). Put
$$
 L_i=2+\min\left\{
 |B_i\cap\bigcup_{j\ne i}B_j|,\quad
 2|\{j\ne i:B_i\cap B_j\ne\varnothing\}|\right\}.
$$
A sharper choice is any upper bound, at least two, on the number of points a single row uses in $B_i$. With $D=2k+1$, $p=DC/N$, require
$$
       \sum_i\left[\frac{D(4L_i+3)^3}{N}
                         + 16(L_i+1)^2 p^2\right]<\frac12 .           \tag{5}
$$
In particular allow $q=O(C/\log C)$, $L_i=O(C^\beta)$ and $k=O(C^\lambda)$ for $\beta,\lambda\ge0$ with
$$
                  \lambda+3\beta<1,\qquad \lambda+\beta<1/2.
$$
This includes a common intersection of polynomial size shared by all the bases with otherwise disjoint parts. It also permits arbitrarily large overlaps between a bounded number of neighbours per base. One may discard a redundant larger base containing another before applying the theorem, since the union test for the smaller base implies it for the larger one.

**Proof.** Each site picks all blockers against the union of the entire previous rows, irrespective of which bases drew those points. Choices at the current site may overlap. Every chosen point is a neighbour of the same centre. Singleton blockers remain isolated, and the formula for $L_i$ bounds the row load. An earlier row alone admits at most $(4L_i+3)^3$ possible current centres by the joint exclusion and the elementary recursion $R(4,t)\le\binom{t+2}3$ (split at one vertex into neighbours and non-neighbours). This pays the first term.

Fix the current centre and base and put $L=L_i$. Extract a sublist of at most $2L(L+1)+1$ blockers such that any set of at most $L$ points hitting the sublist hits everything. If there are $L+1$ disjoint blockers take those. Otherwise the union of a maximal disjoint family has at most $2L$ points and hits everything. At each of these points keep its singleton if present, otherwise retain up to $L+1$ incident pairs, retaining all if fewer exist. Any omitted pair touches a point forced by its singleton or by $L+1$ distinct partners. This proves the assertion.

If the earlier rows together prevent every choice but no individual one does, a fixed first blocker in this sublist meets some earlier row. That row misses another sublist blocker, which a different earlier row must meet. There are at most $2\cdot2(2L(L+1)+1)$ ordered point choices, and the two raw draws cost at most $p^2$ after summing over distinct earlier indices. This proves (5) without an exponential dependence on $L$. Keep $k+1$ positions as before. The smaller exponent for general overlaps buys the freedom to have many points per payment.

[Finite checks](sparse_sites.py) exercise the three failure records, test the bounded sublist and rebuild the physical output. The gap is a cover satisfying these budgets. In particular the estimates do not handle an unrestricted family of heavily overlapping traces.
