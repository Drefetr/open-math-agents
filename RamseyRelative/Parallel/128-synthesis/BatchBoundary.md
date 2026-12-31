# The sharp order for a batch of new blocks

**Correction and result.** The final test of [Forcing blocks](ForcingBlocks.md) had a valid implication with an impossible premise for batches of size at least two. The correct upper boundary for $j$ independent proposed vertices with at most $j$ incident constraints is
$$
                            |R|\le M(h-j)+j.                       \tag{1}
$$
At equality each new block occurs individually with the old family. Full simultaneous occurrence can fail. A common maximum of a smaller extremizer gives an exact test in the disjoint case. A single independent row on that extremizer gives a sufficient construction.

## 1. Paying for the whole batch

Keep the [fixed constraint system](JointWitnesses.md) in one minimum-marked first failure. Its rank is $C$ and $s(D)$ denotes its rank on $D$. A set intrinsically safe in $G[D]$ is independent in this system. Thus $|D|>M(a)$ forces $s(D)>a$ for $0\le a<C$.

As in [the completion test](ForcingBlocks.md#1-reverse-the-order-test), $U$ induces precisely a family $P$ of disjoint blocks (bare pairs or retained triangles). Write $r=|U|-|P|$, $h=C-r>0$. A disjoint region $A$ has no constraint crossing between it and $U$ in their union, so $s(A)\le h$. We can take $U$ empty. A joint witness for additional blocks in $A$ will always include $U$.

Take disjoint $J,R\subseteq A$, $J$ independent in the system, $j=|J|\ge1$. Set $k=h-j\ge0$. Call the constraints of $R\cup J$ meeting $J$ the records. Project each to its nonempty part in $R$, keeping multiplicities. Let $\tau$ be their transversal number. For any transversal $X$,
$$
 s(R-X)\le k,\qquad |R|\le M(k)+\tau.                             \tag{2}
$$
The first inequality holds because every independent selection there can take **all** of $J$ back. Apply the order bound with a minimum transversal for the second inequality. In particular at most $j$ records imply (1).

The older test took $|R|>M(h-1)$ without assuming independence of $J$. In that situation there is an independent $h$-set in $R$. Adding $J$ to it requires at least $j$ deletions. If there are at most $j$ records then they are all present, disjoint and use exactly one point each of $J$. Hence $J$ is independent after all. For $j\ge2$ the disjoint-edge bound gives
$$
             M(h-1)\ge M(k)+2(j-1)\ge M(k)+j.
$$
This proves impossibility. It leaves the degree and sampling tests of the preceding paper unchanged.

## 2. Equality forces a family of actual extremizers

Suppose $|R|=M(k)+j$ with at most $j$ records. Their projections $S_1,\ldots,S_j$ on $R$ must be disjoint, since otherwise $\tau<j$. This does not yet say their parts in $J$ are disjoint. Choose **any** $x_i\in S_i$ and put $X=\{x_1,\ldots,x_j\}$, $D=R-X$. By (2), $G[D]$ has intrinsic cap at most $k$ on $M(k)$ vertices, hence exactly $k$ by strict increase of $M$ and smaller-cap comparison. For $k=0$ this is the empty graph.

For every $i$, $D+x_i$ has order $M(k)+1$, so it supplies an intrinsically safe $(k+1)$-set. Such a set contains $x_i$ and consists otherwise of a $k$-set in $D$. Adding $J$ gives $h+1$ vertices and the only possible constraint is record $i$. Thus it must occur. Together with $U$ this is a joint witness for $P$ and record $i$. In particular an inclusion-maximal family $P$ forces strict inequality in (1). The argument works for all choices of the $x_i$, without identifying maxima from different choices.

More generally, at equality in (2), for every minimum transversal $X$ and every $x\in X$ the only records that can appear in the same construction are those hit by $X$ just at $x$. If $P$ is maximal, at least two must occur on **each** such $(k+1)$-set after adding $J$. Thus there must be at least $2\tau$ records when $\tau>0$. The private records for different $x$ are disjoint lists.

## 3. A common maximum, with the omissions chosen jointly

Continue at equality in (1) with at most $j$ records. Write $f_i$ for the full record with projection $S_i$. For fixed $X,D$ and any index set $I$, a sufficient condition is
$$
 \exists T\subseteq D,\quad |T|=k,\qquad
                 T\cup\{x_i:i\in I\}\text{ independent in the system}.     \tag{3}
$$
In fact adding $J$ to this set gives $h+|I|$ vertices with at most the records indexed by $I$. Hence all these records occur and are disjoint by the rank bound. In particular a shared point in $J$ can itself prevent (3).

When the full records are disjoint, (3) for **some** choice of $X$ is also necessary for realising exactly $P$ and the indicated records inside $U\cup R\cup J$, with $U$ present. To prove this, take the $h+|I|$ points outside $U$ in such a realisation. Each record has a distinct single point of $J$. For each $i\notin I$ choose a missing point of $S_i$ as $x_i$ if possible. If all of $S_i$ is present, its point of $J$ must be absent. Exchange any $x_i\in S_i$ for that point of $J$. This creates no constraint since that point occurs only in $f_i$. Now all points of $J$ are present: if one were still absent, inserting it would give more than $h+|I|$ points with at most $|I|$ constraints. For $i\in I$ choose any point of $S_i$ as $x_i$. Removing $J$ leaves an independent set of the form in (3). This proves the converse.

## 4. A sufficient test using the extremal order

For **every** independent set $L$ of the graph $G[D]$ some intrinsically safe $k$-set in $G[D]$ misses $L$. Add a fresh vertex adjacent just to $L$. This introduces only bare edges and keeps the graph four-clique-free. At order $M(k)+1$ an intrinsically safe $(k+1)$-set exists by smaller-cap comparison. It must use the new vertex and avoid $L$. No old marking changed.

Consequently (3) holds if the chosen points $X_I$ are independent in the system and one graph-independent $L\subseteq D$ hits all constraints in $D\cup X_I$ crossing the split, on their $D$ side. This tests simultaneous compatibility using a single extremizer. In particular it suffices that $X_I$ be graph-independent and $\bigcup_{i\in I}N_D(x_i)$ be graph-independent. On the candidates with independent individual neighbourhoods, join two if they are adjacent or if there is a length-three path between them with both internal points in $D$. Every independent set of this auxiliary graph gives simultaneous blocks.

There is a restriction specific to a record with $S_i=\{x_i,y\}$. The vertex $y$ is in $D$ and **every** independent $(k+1)$-set in $D+x_i$ must contain $y$, by the argument of section 2. Therefore $G[N_D(x_i)]$ cannot be bipartite. Otherwise choose from each component one shore to include $y$ and every isolated vertex. The resulting independent set contains all bare neighbours in $D$ and covers every link edge there (a bare contact is isolated in the neighbourhood). The preceding construction produces a $k$-set missing this shore, to which $x_i$ can be added without a constraint. It misses $y$, impossible. The obstruction must persist after **every** choice of omissions in the other records and with either endpoint playing $x_i$.

## 5. Sharpness and incompatibility

For any $k\ge0$ and $j\ge1$ take a triangle-free Ramsey extremizer of order $M(k)$ and independence number $k$, and $j$ separate edges $x_i y_i$. Take $J$ to be the $y_i$ and $R$ the rest, with empty $U$. The cap is $h=k+j$ and (1) is tight, with full simultaneous gain.

For a failure at the very same boundary take the six-vertex path
$$
                    y_1,\ x_1,\ a,\ b,\ x_2,\ y_2 .
$$
Here $D=\{a,b\}$, $k=1$, $j=2$, $h=3$. Each record is individually realisable. But $x_1$ needs $b$ and $x_2$ needs $a$ from the same edge. There is no common maximum. The length-three conflict in section 4 is necessary in this example. Adding any number of separate requested edges preserves the incompatibility at equality. Neither family is a first failure.

### The compatibility problem can contain the entire extremizer

In fact take **any** triangle-free Ramsey extremizer $D$ on $m=M(k)$ vertices with $k\ge1$. For every $v\in D$ add an independent candidate $x_v$ adjacent to exactly $N_D(v)$ among the old points. Add a private leaf $y_v$ at $x_v$. There are no other edges. Use $J=\{y_v\}$, $X=\{x_v\}$, $R=D\cup X$, with empty $U$. This graph is triangle-free because every new neighbourhood into $D$ is independent. Its original cap is $h=k+m$, since each private edge contributes at most one point to an independent set and all leaves can join any maximum of $D$. Equality holds in (1).

For a maximum independent set $T$ of $D$,
$$
                   T\cap N_D(v)=\varnothing\quad\Longleftrightarrow\quad v\in T.
$$
This is maximality of $T$ and independence. Thus the simultaneous batches are **exactly the subsets of maximum independent sets of $D$**, read on the corresponding indices. Every vertex occurs in a maximum by the independent-row argument applied to $N_D(v)$. The largest batch has size exactly $k$ among $M(k)$ individually available blocks, even though all candidates are mutually nonadjacent and have independent neighbourhoods into $D$. The six-vertex path is the case $D=K_2$.

The fraction $k/M(k)$ can be arbitrarily small. For a self-contained proof, on $N$ vertices take independent edge probability $N^{-2/3}$. The expected triangle count is at most $N/6$, so the probability of more than $N/2$ triangles is at most $1/3$. For $s=\lceil 4N^{2/3}\log N\rceil$, the expected number of independent $s$-sets is at most $N^s\exp(-N^{-2/3}s(s-1)/2)=o(1)$. Delete one vertex per triangle in a simultaneous good outcome. This gives $M(s-1)\ge N/2$, as required. The controls remain below first-failure order. Three disjoint copies of $D$ have order $3m$ and independence $3k\le m+k$ since $M(k)\ge2k$.

[Checks](batch_boundary.py) compare normalised simultaneous witnesses with a direct search on small controls. These are symbolic paper proofs. They settle the batch threshold and separate individual from simultaneous completion, but do not force a suitable family in every first failure.
