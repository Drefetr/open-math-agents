# Disjoint blockers on a graph of simultaneous erasure requests

At Ramsey order, there is a growing-degree graph of actual requests on $\Theta(C\log\log C/\log C)$ labels. On each prescribed maximum these labels have disjoint blockers totalling $\Theta(C)$, including both ends of every request. Repetitions of the same erasure maximum can be removed from the accounting. The remaining **sum over distinct maxima** of their extra entrant counts is $\Omega(C\log\log C)$ on each prescribed base for internal requests and $\Omega(n\log C)$ for the full incident list.

## 1. Statement

Let $G$ be four-clique-free of safe rank $C$ and order $n\ge M(C)$. Safety excludes original bare edges and triangles. Fix a positive fraction of the vertices as a candidate region, a fixed number $h\ge1$ of prescribed maximum safe sets $T$, and $0<\alpha<1$. Write $t=\log\log C$, $g=(\log C)/t$. For sufficiently large $C$ there is a set $I$ of $\Theta(C/g)$ candidates outside all prescribed maxima and a spanning subgraph $H$ of $G[I]$ with the following properties.

1. On every prescribed $T$, each $x\in I$ gets $k=\Theta(g)$ disjoint blockers, either bare neighbours in $T$ or pairs in $T$ forming a triangle at $x$. **All assigned points on that base are distinct** across blockers and labels. They need not be private neighbours.
2. The minimum degree of $H$ is $\Omega(t)$ and the maximum degree of $G[I]$ is $O(t)$. Every edge of $H$ belongs to no triangle of $G[I]$. Either all those edges are originally bare, or each has at least $C^{1-\alpha}$ common neighbours outside $I$ and the prescribed maxima in the original graph.
3. For each $x\in I$ one can also reserve $\Omega(C/t)$ original neighbours outside $I$ and the prescribed maxima, distinct over all reservations. These edges can be taken of the same original type as the edges of $H$.

These assertions use no extremal tie-break. For the erasure conclusions below also assume each edge erasure admits a safe $(C+1)$-set, as in the [maximum-order choice](DistanceRecovery.md). The induced graph $G[I]$ can have edges outside $H$.

## 2. Selecting the labels

First prepare potential blocker lists for all but a small fixed fraction of candidates. On each $T$ use [link splitting](LinkSplitting.md#5-exchanges-and-exclusions) with exceptional fraction less than the candidate fraction divided by $4h$. It gives $\xi,\lambda>0$ such that after setting aside any $\xi C$ or fewer base points, all but the allowed number of outsiders have at least $\lambda g$ disjoint blockers in the remainder. Choose $k=\lfloor\lambda g/16\rfloor$.

Use the [saturation procedure](PatternSampling.md#3-from-individual-contacts-to-simultaneous-multiplication) separately on each base. In any order give each outsider $4k$ disjoint blockers avoiding points already used $D=\lceil 8kn/(\xi C)\rceil$ times. Keep only complete lists. At most $\xi C$ points ever saturate. A failed greedy maximal attempt uses fewer than $8k$ points meeting every blocker outside the final saturated set, so only the allowed number fail. By [Ramsey order and the independence bound](OppositeEndpoints.md#2-choosing-labels-with-many-opposite-endpoints-and-few-shared-contacts), $n=\Theta(C^2/\log C)$ and $D=O(C/t)$. Discard failures and the prescribed maxima, leaving a positive fraction.

Call $x,y$ incompatible if on some base at least $k$ blockers of $x$ touch the list of $y$, or conversely. Each $x$ has $O_h(D)$ incompatible partners. Indeed its at most $8k$ points per base have total list load at most $8kD$. Either direction requires at least $k$ common points by disjointness within lists.

Apply [TwoScales](TwoScales.md#1-statement) on the successful candidates with exponent $\alpha/2$. Before extracting its subgraph $J$, delete incompatible edges and edges with at least $C^{1-\alpha/2}/2$ common neighbours in the union of prescribed maxima. The first cost is $O_h(nD)=o(nC)$. The second is $O_h(C^3/C^{1-\alpha/2})=o(nC)$ by summing at most $C^2$ pairs per base point. Thus $J$ has minimum degree at least $\beta C$ and at least $\beta nC$ edges. Each has at most $KC/g$ common neighbours in $G$ and either all are bare or each has at least $C^{1-\alpha}$ common neighbours outside the bases. All vertices of $J$ are candidates.

### Sampling at the larger rate

Sample vertices of $J$ independently with probability $p=\theta t/C$, for a sufficiently small fixed $\theta>0$. Discard a sampled vertex if any of the following applies.

* On some base more than $3k$ of its blockers meet other sampled lists.
* It has more than $Lt$ sampled neighbours in $G$.
* More than $\beta C/2$ of its $J$-neighbours have more than $Lt$ sampled $J$-neighbours.

Keep an edge of $J$ only if both ends survive and it has no sampled common neighbour in $G$. To check the losses condition on sampling **both ends of one given edge**. Each endpoint loses fewer than $k$ blockers per base to the partner. Expected losses to all further samples are at most $8kDp$ per base. By Markov the first test costs at most $4hDp$ per endpoint. The second costs at most $(1+pC)/(Lt)$. At each neighbour the expected sampled degree is at most $2+pC$, so the third costs at most $2(2+pC)/(\beta Lt)$ per endpoint. The common-neighbour test costs at most $pKC/g=o(1)$. Choosing $\theta$ small, then $L$ large, leaves conditional survival probability at least $1/2$. No independence of these tests is assumed.

Write $m$ for the retained edge count and $s$ for the original sample size. Some outcome satisfies
$$
 m-(\beta\theta/4)t s\ge (\beta/4)nCp^2
$$
by expectation. Prune vertices of retained degree below $(\beta\theta/4)t$ until none remain. At least $(\beta/4)nCp^2$ edges remain. Since retained degrees are at most $Lt$, the final order is $\Omega(np)=\Omega(C/g)$. It is $O(C/g)$ by the disjoint surviving blockers. Restrict to any $k$ untouched blockers per vertex per base. This proves the first two assertions.

Each final label has at least $\beta C/2-Lt\ge\beta C/3$ unsampled $J$-neighbours with sampled degree at most $Lt$. For any set of labels their union of such neighbours has size at least $\beta C/(3Lt)$ times the set size by counting incidences. Hall applied to that many copies per label, rounding down, gives the simultaneous reservations. All reserved vertices lie outside the original sample.

## 3. Every choice of actual witnesses

For each edge $xy$ of $H$ choose any excess witness $W_{xy}$ after erasing that edge. Every original conflict in it uses both ends. The two directed records $S_{x,y}=W_{xy}-\{y\}$ and $S_{y,x}=W_{xy}-\{x\}$ are original maxima. For marked edges every such witness contains a supporting tip outside $I$, since the edge has no tip in $I$. The chosen tip need not avoid the prescribed bases.

For each prescribed $T$, put $B=W_{xy}\cap I$. All assigned blockers of every label in $B$ must be hit by $T-W_{xy}$, since their conflicts use just one label. Consequently
$$
 |T-W_{xy}|\ge k|B|,\qquad
 |W_{xy}-(T\cup I)|\ge 1+(k-1)|B|. \tag{3}
$$
For every subfamily of edges the union of omissions thus has size at least $k$ times the number of incident labels, since the assigned points are globally disjoint on that base. This already gives linear union size on a matching of size $\Omega(|I|)$, which exists by the degree bounds.

For fixed $x$ the $S_{x,y}$ are distinct over its $H$-neighbours. Otherwise two different neighbours $y,z$ can each enter the same $S-\{x\}$ separately, and they are nonadjacent by the no-triangle property. They could enter together, exceeding the cap. In fact this argument applies to **any choices** of the records. Therefore one maximum $S$ can represent at most $|S\cap I|$ directed records. If $\mathcal S$ consists of the distinct records from any nonempty set $D$ of directions, then
$$
 \boxed{\quad
 \sum_{S\in\mathcal S}|S-(T\cup I)|\ \ge\
 (k-1)|D|+k|\mathcal S|.\quad} \tag{4}
$$
Indeed (3) gives at least $k+(k-1)|S\cap I|$ extras per distinct record. Taking both directions of all edges gives $\Omega(Ct)$ since $|E(H)|=\Omega(tC/g)$. If every record has at most $q$ extras, then $|\mathcal S|\ge(k-1)|D|/(q-k)$ for $k>1$. This counts repeated vertices in different maxima. It is not a bound of order $Ct$ on the union of extras.

## 4. The full incident list and simultaneous exchanges

Use all directions $x\to y$ with $x\in I$ and $y\in N_J(x)-I$. There are $\Omega(C|I|)=\Omega(nt)$, including the $\Omega(n)$ reservations. Choose an actual erasure witness separately for each. For any sublist $D$ of these directions and its distinct records $\mathcal S$ we have
$$
 \boxed{\quad\sum_{S\in\mathcal S}|S-(T\cup I)|\ge (k-1)|D|/2.\quad} \tag{5}
$$
Indeed any original maximum $S$ misses at least $k|S\cap I|$ points of $T$. A fixed $x\in S\cap I$ can serve at most two directions with that record. Their endpoints form a clique by simultaneous insertion into $S-\{x\}$ of any two nonadjacent ones, and $N_G(x)$ is triangle-free. This proves (5), giving $\Omega(n\log C)$ for the full list and $\Omega(ng)$ even on the reservations alone.

For a single repeated record $S$, draw the bipartite graph of its directions from labels in $S$ to endpoints outside $S$. It also has degree at most two on the endpoint side. In fact every original conflict in $S\cup\{y\}$ must contain $y$ and **every** label $x$ serving that $y$, and at least one conflict exists by the cap. Thus $r$ repetitions give a matching of at least $r/2$ by alternating along paths and even cycles. Choose an independent subset of the matched endpoints as follows.

Write $m$ for the matching size. If a matched endpoint sees at least $m^{2/3}$ other matched endpoints, their induced graph is triangle-free. A neighbourhood of order at least $m^{1/3}$ inside that graph is independent, and if none exists greedy selection there gives $\Omega(m^{1/3})$ points. Otherwise greedy independence on the matched endpoints gives the same order. Every subset of these independent endpoints replaces its corresponding labels **in the same maximum**. Indeed each individual substitution is safe, deletion of further labels preserves that safety and no conflict uses two chosen endpoints. Distinct subsets yield distinct original maxima. If $L$ denotes the number of original maxima then
$$
 r=O((\log(2L))^3),\qquad
 |\mathcal S|=\Omega\left(\frac{|D|}{(\log(2L))^3}\right).
$$
No addition of these families across different starting records is used.

Finally $G[I]$ is four-clique-free of average degree $O(t)$. The [independence input](https://arxiv.org/pdf/2611.04297#page=5) gives an independent subset of size $\Omega((C/g)\log(t)/t)=\Omega(C\log\log\log C/\log C)$. It retains the disjoint blockers and reservations. It cannot retain the internal edges of $H$, but (4) still applies to all directions leaving that subset using the original $I$ in the bill.

This is a paper proof. [Checks](request_graph.py) exercise the conditional sampling estimates, disjointness and repeated-record accounting. No independent union of witnesses or common choice of their tips is assumed. The remaining gap is that many different maxima can draw repeatedly on the same extra vertices.
