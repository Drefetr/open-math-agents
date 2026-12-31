# A sparse cover or a payment after all deductions

[BothDeficits](BothDeficits.md) left the sign of the payment after **both** deficits and the inserted population open. Here the candidates already belong to one of the two selections. Failure of a positive margin in both directions forces a sparse bipartite graph of actual contacts covering every remaining mixed conflict. This applies without a cleared cut. A repeated owner can charge the budget many times, so counting distinct owners alone would not prove the result.

## 1. Finite alternative

Let $S,T$ be disjoint originally safe sets in a four-clique-free graph of safe cap $C$. Write
$$
 d=2C-|S|-|T|,\qquad D=d+h
$$
for any integer $h\ge0$. Safety excludes original bare edges and triangles throughout. In either direction call the two sides $V,E$. For independent $X\subseteq V$, let $c_E(X)$ be the minimum omissions from $E$ needed to admit $X$. These are precisely the transversal costs of the union of the singleton and pair blockers of the owners in $X$. Write $M(a)$ for the largest triangle-free order of independence number at most $a$, with $M(0)=0$.

Either some direction has
$$
                   c_E(X)-|X|-d>h,                                  \tag{1}
$$
or **for every integer $p\ge2$** one can delete at most
$$
        B_p(D)=2p\sum_{j\ge1}M\left(\left\lfloor
                    \frac{D}{jp-1}\right\rfloor\right)              \tag{2}
$$
points per side and orient a set of remaining original crossing edges with outdegree at most $p-1$ so that every surviving mixed forbidden clique contains a chosen edge. Only $jp\le D+1$ contributes. The underlying bipartite graph contains a matching of size at least
$$
                         C-d-2B_p(D).                               \tag{3}
$$
At $p=2$ every component has at most one cycle. At all widths the graph is a sufficient test for joint safety by independence. Its edges need not be originally bare.

### Small supports for exact prices

A family of nonempty singletons and pairs of transversal number at least $p$ contains a subfamily of price exactly $p$ on at most $2p$ points. Minimise by inclusion. Removing one constraint reduces price by exactly one, since adding any one of its points repairs a cover. Thus each support point occurs in some minimum cover.

Fix a minimum cover $L$ and let $I$ be the remaining support. Every subset of $I$ has at least its size in pair neighbours in $L$. Otherwise take a minimal deficient $J$ and a minimum cover $K$ meeting $J$. It contains all neighbours of $J-K$, at least $|J-K|$ by minimality. Replacing $K\cap J$ with the missing neighbours of $J$ decreases its size, impossible since $J$ contains no constraint. Thus $|I|\le |L|=p$. This is the [cover argument](SharedSavings.md#3-reserving-full-blockers-on-both-sides) applied to the entire support.

### Repeated reservations

Fix one direction. While some owner in $V$ has price at least $p$ on the remaining $E$, reserve such a subfamily and remove its support from $E$. **Keep the owner available.** Write $r_v$ for the number of times it is used. For every independent $X\subseteq V$ disjoint supports give
$$
               c_E(X)\ge p\sum_{v\in X}r_v
$$
on the original side. Thus if (1) fails, every independent subset of $U_j=\{v:r_v\ge j\}$ has size at most $\lfloor D/(jp-1)\rfloor$. The graph on $U_j$ is triangle-free by safety of $V$. Hence
$$
 |U_j|\le M(\lfloor D/(jp-1)\rfloor),\qquad
 \text{points removed}\le 2p\sum_v r_v=2p\sum_j |U_j|\le B_p(D).
$$
A violation at any layer produces (1) directly using owners from that layer. In particular the deduction for the inserted population is paid once per owner. Any independent set witnessing the layer violation may be trimmed to $\lfloor D/(jp-1)\rfloor+1$ owners.

Run both directions separately on the original sets and take the two remainders together. Prices can only decrease under restriction with witnesses frozen. From each surviving owner draw edges to a minimum cover on the opposite remainder. Every bare crossing pair is covered and every crossing triangle is covered from its unique minority vertex. If both directions choose the same edge, keep either orientation. Any independent set of this graph is originally safe. Its order minus its maximum independent size is the matching number by König's theorem, giving (3). At outdegree one every subgraph has at most as many edges as vertices.

## 2. Consequence at the least failing cap

Take **any** original maximum $S$ and any intrinsic maximum $T$ after deleting $S$, at order $n>M(C)$ at the least failing cap. Then $T$ is originally safe. For $d=C-|T|>0$ smaller-cap comparison and disjoint union give
$$
             M(d)\le M(C)-M(C-d)\le M(C)-n+C<C .
$$
Thus $d=O(\sqrt{C\log C})$ by [Ramsey growth](RankLoss.md#1-the-price-through-a-vertex). One may take $h=\lfloor\sqrt{C\log C}\rfloor$. Either the full net margin exceeds this scale or **the same prescribed pair** admits the covers above with
$$
 B_p(D)=O\left(\frac{D^2}{p\log(2+D/p)}\right)
           =O(C/p)\qquad (2\le p\le C^{1/3}).                     \tag{4}
$$
Indeed put $z=D/p$. For $j\le\sqrt z$ use $M(\lfloor 2z/j\rfloor)=O(z^2/(j^2\log(2+z)))$; the remaining sum is $O(z^{3/2})$ for $z\ge1$. Bounded $z$ follows directly. The first estimate also holds outside the displayed range.

For any growing $p$ in this range the matching misses $o(C)$ points. One may also ensure maximum degree at most $p^2+p$ by discarding vertices of indegree above $p^2$, at most $2C/p$ in total. All the covers can use **nested deletions** at dyadic widths up to $C^{1/3}$ by taking at each width the union of deletions at that and larger dyadic widths. The geometric sum preserves $O(C/p)$ and one restricts the corresponding graph. The chosen edges need not be nested.

With $h=0$ the exact price gives a different conclusion. If $M(d)=o(C)$, width two already costs $o(C)$ by (4)'s first estimate. Thus failure of even a unit surplus forces a spanning collection of trees and unicyclic components on all but $o(C)$ points, with a near-perfect matching. For example the hypothesis holds if $M(C)-M(C-a)>C$ for some $a=o(\sqrt{C\log C})$ with $1\le a\le C$, since then $d<a$. No such jump hypothesis is used for the growing-width conclusion.

## 3. What this distinguishes

The [bank example](BothDeficits.md#exact-accounting-control) attains zero in its specified comparison. On the original two banks its mixed edges have high degree. Even a single bank point has price at least $n-a$ on the other bank in that notation, giving strictly positive net margin at $h=0$. Thus that control cannot obstruct all choices in (1).

A disjoint union of bare edges with one endpoint of each edge on each side has zero margin for every choice and satisfies the cover conclusion with no deletions. This example lies below Ramsey order. The unresolved case is whether the sparse covers can occur for every prescribed maximum and every corresponding intrinsic remainder at first failure. The contacts cover conflicts inside the two selections only. They do not control the exterior witnesses needed for a recovery of graph order. Even (1) is a payment comparison, not itself such a recovery.

[Finite checks](sparse_cut_payments.py) use the original conflicts throughout. This is a paper proof.
