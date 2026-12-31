# Sharing blockers across the full Ramsey template

The cost of reserving a separate blocker for every site in [NeighbourhoodReservations](NeighbourhoodReservations.md) can be removed, even at $k=C$. The two ingredients are a short certificate of a failed group of rows and a count of independent groups in the **same** triangle-free template. Matched labels fund a small common deletion so only large groups have to pass this test.

## 1. Result

Let $G$ have maximum order $n=L(C)>M(C)$ at a least failing cap, where $M$ is triangle-free Ramsey order. Delete any $0\le k\le C$ vertices to get $H_0$. Put
$$
 b=\min\{s:M(s)>k\},\qquad l=\log C,\qquad g=l/\log l .
$$
Safety excludes bare edges and triangles of the indicated graph. Take $q\ge1$ safe sets $A_i$ of $H_0$, with deficits $a_i=C-|A_i|$. Suppose every inclusion-maximal safe $T$ of $H_0$ with $d=C-|T|<b$ has
$$
                     |A_i\cup T|\le C+h_i
                     \quad\text{for some }i.                       \tag{1}
$$
Here $h_i\ge0$ may be paid from a common set $Z_0\subseteq V(H_0)$ of at most $\lfloor b/2\rfloor$ points, meaning $h_i\le |A_i\cap Z_0|$. In particular $\sum_i h_i\le\lfloor b/2\rfloor$ suffices for integral allowances when the sets have the required sizes.

For an absolute $c>0$ and all sufficiently large $C$,
$$
              \boxed{\quad \sum_i a_i+qC/l\ \ge\ c C/\log l .\quad}       \tag{2}
$$
In particular **every opening up to and including $C$ requires $\Omega(g)$ covering sets of deficit at most $C/l$**. For fixed $q$ and total deficit $o(C/\log l)$ a single maximal $T$ escapes all sets even with $h_i=\lfloor b/(2q)\rfloor$. No compatibility or sparsity hypothesis is imposed on different sets.

We use the internal mixed-conflict estimate and [classical Ramsey growth](RankLoss.md#1-the-price-through-a-vertex). We do not use the stronger conditional independence input mentioned in NeighbourhoodReservations.

## 2. Counting independent site groups

For $k\ge\sqrt C$ take **any** triangle-free $Q$ of order $m=M(b)$ and independence $b$. We have $k<m\le k+b+1$ by deleting a closed neighbourhood, and $m=\Theta(b^2/\log b)$. For $2\le j\le b$ the number of independent $j$-sets satisfies
$$
             i_j(Q)\le (K m/j)^j\exp(-\gamma j^2 l/b) .           \tag{3}
$$
Here and below $K,\gamma>0$ denote absolute constants, which may change between estimates.

To see the degree bound needed for (3), consider a triangle-free graph on $s$ points of maximum degree $\Delta\ge2$. In a uniform independent set $I$ condition on its part outside a vertex's closed neighbourhood. If $t$ neighbours remain available, the conditional probability of selecting the vertex is $1/(1+2^t)$ and the expected number of selected neighbours is at least $t/4$. Thus $\Delta$ times the former plus the latter is at least a constant times $\log\Delta$, splitting at $t=(\log_2\Delta)/2$. Sum over vertices to get $\alpha\ge\mathbb E|I|\ge c_1 s\log\Delta/\Delta$.

While the remaining template has size $s\ge m C^{-1/16}$, $s/b\ge C^{1/8}$ for large $C$. Greedy colouring gives $\Delta+1\ge s/b$ and the degree bound just proved gives $\Delta\ge c_2 s l/b$. Scan a maximum-degree vertex of the remaining graph with fixed tie-breaking. If it belongs to the independent set being encoded, record it and remove its closed neighbourhood. Otherwise remove just that vertex. Stop after $t=\lfloor j/2\rfloor$ records. The remaining size is at most
$$
             m\max(C^{-1/16},\exp(-c_2 t l/b))
                     \le m\exp(-c_3 j l/b).
$$
The unordered record determines the scan up to stopping, by testing membership in the record. All other selected vertices remain. Choosing the record and then the remaining $j-t$ points gives (3) by the binomial bound.

## 3. A short certificate for a common omission set

A blocker of a centre on a set is a bare neighbour singleton or a pair forming a triangle with the centre. Suppose every site receives a centre and, for each index, $r$ disjoint blockers on that index's set. Its row consists of the union of all its blockers. For a fixed index the **footprint** of a site consists of just its $r$ blockers' points, at most $2r$ points.

For a group of $j$ sites call it a failure on that index if fewer than $j$ points meet all $rj$ blockers. A maximal sublist of sites with disjoint footprints then has size $s<j/r$, because each member costs $r$ distinct hits. Every remaining footprint meets the union of the recorded footprints. That union has size at most $2j$. This certificate avoids counting the possible omission sets.

Suppose there is a common pool of at least $\eta n$ centres with fixed lists, for constant $\eta>0$. Give sites independent uniform centres from the pool as a reference distribution. Given the centres of any proposed record of size $s<j/r$, each other site in the group meets its union with probability at most $2jC/(\eta n)$, since all footprint points are neighbours of their centre and degrees are at most $C$.

In the actual assignment process the sites in order, choosing uniformly subject to avoiding the rows of earlier neighbours. Each row has at most $2qr$ points and $\Delta(Q)\le b$. This excludes at most $2qrbC=o(n)$ candidates for $q,r=O(g)$. For every fixed group of $j$ sites its joint point probabilities are at most $2^j$ times the reference probabilities. Indeed at each specified position the conditional atom bound holds for every previous history, including histories on the intervening sites. This argument permits records containing sites later than the sites they certify.

Summing over at most $2^j$ records, the probability of failure for one group and index is at most
$$
                    4^j(K j l/C)^{j(1-1/r)} .                    \tag{4}
$$
Take $r=\lfloor c_4 g\rfloor$ for a sufficiently small fixed $c_4>0$. Multiply (4) by (3). Since $m\le2C$ and $l/r=O(\log l)$ the result is at most
$$
                      \exp\{j(K_1\log l-\gamma j l/b)\}.
$$
Consequently, with $R=\lceil K_2 b/g\rceil$ for a sufficiently large absolute $K_2$, the sum over $R\le j\le b$ and $q=O(g)$ indices tends to zero. Fix a single assignment in which **every independent group of at least $R$ sites requires at least its size in omissions on each index**. The smaller groups may fail.

## 4. Supplying all centres in one graph

We record the quantitative version of the [blocker lemma](AssignedBases.md#4-a-lower-bound-against-every-preselected-family). For a safe set of deficit $a$ in $G$, the number $N$ of outsiders with fewer than $r$ disjoint blockers on it is at most
$$
                         K C(a+C/l)/g .                           \tag{5}
$$
Here are the details of the dependence on $a$ and $N$. For each such outsider request deletion of the union of a maximal disjoint blocker list, at most $2r$ points. Use the hard-user sampling argument in that lemma with parameters $l,\lceil l^2\rceil,C$. All weight and edge estimates there hold before assuming $N$ is a positive fraction. In particular the maximum weight is at most $(2l\lceil l^2\rceil)^{2r}\le C^{1/4}$ by choosing $c_4$ small. Expected deletions are at most $C/l+2rN/(Cl)=O(C/l)$, since $N\le n=O(C^2/l)$ by smaller-cap comparison after deleting a closed neighbourhood. Conditional sampling with multiplier $\theta=C^{-1/4}$ therefore gives sampled order $V$, edge count $E$ and deficit plus deletions $A$ with
$$
 \mathbb E V=\theta N,\quad \mathbb E E=O(\theta^2 CN),\quad
 \mathbb E A\le a+O(C/l),\quad \alpha(\text{sample})\le A.
$$
The independence bound holds because every sampled outsider has its deletion request met. If $\theta N\le 2C^{3/2}$, (5) already holds for large $C$. Otherwise the [mixed pair bound](MixedConflicts.md#1-a-uniform-lower-bound-on-every-conflict-cover) on $V\ge C^{3/2}$ with cap $\max(A,\lceil\sqrt C\rceil)$ and Cauchy–Schwarz give
$$
             \mathbb E E\ge c_5 g(\theta N-C^{3/2})^2/(a+O(C/l)).
$$
Comparing gives (5). This uses no uniformity assumption about exceptional sets for different indices.

## 5. Paying for small groups and decoding

Suppose (2) fails for a sufficiently small $c$. Thus $q<cg$. For $k<\sqrt C$, [NeighbourhoodReservations, (2)](NeighbourhoodReservations.md#1-statement) already gives a contradiction since $k+b l=o(C/l)$. Otherwise enlarge $Z_0$ by up to $R$ points per set so $|Z\cap A_i|\ge h_i+R$. All sets are large enough, and $p=|Z|\le b$ since $qR\le b/2$ by choice of $c$. Put $H=H_0-Z$, $B_i=A_i-Z$. For every safe $T$ in $H$ with $d<b$, (1) gives some $i$ with
$$
                              |B_i-T|\le d-R.                     \tag{6}
$$
Indeed safety passes to $H_0$, (1) extends to subsets, and $|A_i-T|\le d+h_i$.

Choose $p$ independent labels $X$ outside all sets in $H$, each with one blocker on each $B_i$, disjoint across labels for that index. As in [NeighbourhoodReservations, Section 3](NeighbourhoodReservations.md#3-supplying-the-data), restrict to labels with total incidence at most $K q l$ on the sets. At each step trim the previous blockers from each set separately. Their summed deficits are at most $\sum a_i+3qb$. By (5) the exceptions together cost $O(cn)+o(n)$, and earlier labels and neighbours cost $o(n)$. The trimmed sets are safe in $G$, and their chosen original blockers persist in $H$.

Now remove $N_H(X)$ from each $B_i$ for the purposes of choosing site blockers. Summed deficits are at most $\sum a_i+qp+Kpql$. Again (5) leaves a common pool of at least $n/2$ centres in $H$ outside all sets and labels with $r$ disjoint blockers per trimmed set. Here $qC+k+p=o(n)$ and $pql=o(C/\log l)$. Fix the lists and apply Section 3.

Use the graph construction of [NeighbourhoodReservations, Section 2](NeighbourhoodReservations.md#2-a-finite-construction), matching $X$ to $p$ independent sites. The same graph checks apply to the larger rows. Each lies in a single old neighbourhood, so a singleton blocker remains isolated in its row, each pair gives a triangle, and old bare edges stay bare. Adjacent rows are disjoint and rows avoid $X$ and $N_H(X)$. The same decoder gives a safe old part $T$ and independent counted sites, say $j$ actual and $v$ additional, of total selection size $|T|+j+v$.

If $j+v>d$, then $d<b$. On the index given by (6), the additional sites force $v$ different omissions among label blockers, all outside the rows. Hence $v\le d-R$, so $j>R$. The actual sites force omissions meeting every one of their blockers on this index, even after restoring labels. By Section 3 these cost at least $j$ further points. This contradicts (6). The output has order $n-k+M(b)>n$ and cap at most $C$, impossible.

## 6. Consequence and limit

For $q$ up to a sufficiently small constant times $g$, greedily choose maximal selections of deficit below $b$ escaping all earlier ones at allowance $h=\lfloor b/(2q)\rfloor$. Each earlier set has deficit below $b=o(C/l)$, so (2) permits the next choice. The resulting sets have pairwise union size greater than $C+h$, hence symmetric difference greater than $2h$ plus their two deficits. The same opening and threshold work for the entire family.

The result controls a cover of all relevant selections. There is no upper bound here forcing such a cover. In particular the method can still fail if the small-deficit selections are sufficiently dispersed. No general comparison or numerical threshold follows. [Finite checks](shared_template.py) exercise the counting, certificate and decoding arguments.
