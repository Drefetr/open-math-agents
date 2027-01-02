# Simultaneous duplication in Ramsey composition

Let $M(a)$ be the maximum order of a triangle-free graph of independence number at most $a$. Write $\eta_t(K)$ for the largest size of an induced subgraph of maximum degree at most one with at most $t$ edges. Without the edge limit write $\eta(K)$ (the dissociation number). Maximize these over **order extremizers** $K$ for $M(a)$ to obtain $D_t(a),D(a)$.

For absolute constants $\rho,\sigma>0$, all sufficiently large $b$ and $1\le a\le\rho b$,
$$
 M(a+b)\ \ge\ M(a)+M(b)+D_{\lfloor\sigma b/\log b\rfloor}(a).       \tag{1}
$$
In particular for $a\le\sigma b/\log b$ the unrestricted $D(a)$ works, shrinking $\sigma$ if needed. All logs are natural.

**Comparison.** [Zifan Yang, An Improved Composition Bound for Triangle Ramsey Numbers, corrected v1.1](https://doi.org/10.5281/zenodo.25314089) gives the bonus $a+1$ for $b\ge a\ge1,\ b\ge3$. We use the idea of duplicating the vertices of an independent set with one extra edge. Here each additional induced matching edge can use its own four-cycle, while a large independent set in the remainder supplies the isolated labels. In an edge-minimal extremizer removing any edge produces an independent set of size $a+1$ in the changed graph, so $D_1(a)=a+1$. Indeed every extremizer has independence exactly $a$ by adding an isolated vertex if necessary, and it has edges since $M(a)\ge 2a$. We do **not** know that $D(a)>a+1$ in general.

## 1. The construction

Use triangle-free graphs $K,H$ of independence numbers $a,b$. Choose an induced matching of $t$ edges together with $s$ isolated labels in the same induced subgraph of $K$. In $H$ require $t$ vertex-disjoint, mutually anticomplete squares and $s$ independent points anticomplete to the squares. No restrictions on their common exterior neighbours are imposed.

Double all $2t+s$ labels by independent twins, lifting every edge of $K$ to the complete join of its fibres. Give the two copies of each doubled label the following respective neighbourhoods in $H$.

* For an isolate use $\{z\},N_H(z)$ at its own independent point.
* For an edge with labels $u_0,u_1$ use its square in cyclic order $x_0,x_1,w_1,w_0$. Write $\bar i=1-i$, $X_i=N_H(x_i)\setminus\{x_{\bar i}\}$, $L=V(H)\setminus(N_H[x_0]\cup N_H[x_1])$ and $D_i=N_H(w_i)\cap L$. Use Yang's rows
$$
                       X_i,\qquad \{x_i\}\cup D_i
$$
for $u_i$. We never assume that the union of two independent vertices' neighbourhoods is independent.

Both rows are independent. Their union for one endpoint is disjoint from the union for the other since adjacent roots have no common neighbour, adjacent helpers have no common neighbour and $L$ is remote from both roots. These are the only adjacent doubled labels that need checking. The resulting graph is triangle-free.

For any independent selection let $T$ be its part in $H$. Its projection in $K$ costs at most $a$. Each doubly used isolate allows its point to be added to $T$. If $u_i$ is doubly used, $T$ avoids both rows. If $x_{\bar i}$ is absent add $x_i$. Otherwise add $w_i$, since $T$ apart from $x_{\bar i}$ lies in $L\setminus D_i$ and $w_i$ is nonadjacent to $x_{\bar i}$. There is at most one such operation per square. All insertions coexist because they lie in mutually anticomplete blocks. Thus the number of doubly used labels plus $|T|$ is at most $b$. We have gained $2t+s$ vertices at cap $a+b$.

## 2. Supply at Ramsey order

A triangle-free graph on $n$ vertices with degree bound $D\ge16$ has independence at least $n\log_2 D/(32D)$. Take a uniform independent set $J$ and expose it off a closed neighbourhood of $v$. If $h$ neighbours remain available, the conditional probability at $v$ is $1/(1+2^h)$ and the conditional expected number of occupied neighbours is $h2^{h-1}/(1+2^h)$. For $h\le(\log_2 D)/2$ the probability alone exceeds $(\log_2 D)/(16D)$. Otherwise the neighbour expectation divided by $D$ does. Sum over vertices and use $\sum_v|J\cap N(v)|\le D|J|$.

Take $H$ of order $n=M(b)\ge c b^2/\log b$ for large $b$ by the [Bohman–Keevash lower bound](https://arxiv.org/abs/1302.6279). Every induced remainder of order $m\ge n/2$ has

1. an independent set of size at least $\rho b$ for some absolute $\rho>0$, by the preceding estimate with $D=b$ since neighbourhoods are independent,
2. a square. Otherwise $\sum_v\binom{d_v}2\le\binom m2$ by counting common neighbours, so the average degree is at most $1+\sqrt m$. At least half the vertices have degree at most $2+2\sqrt m$. Applying the same estimate there gives independence $\Omega(\sqrt m\log m)=\omega(b)$, impossible.

Choose squares successively, excluding their closed neighbourhoods. Each costs at most $4(b+1)$ vertices. For sufficiently small fixed $\sigma$, even after $\lfloor\sigma b/\log b\rfloor$ choices at least half remains. Now take the isolated labels' points from the independent set since $s\le a$. This proves the theorem. The unrestricted assertion uses $t+s\le a$ by taking one endpoint per edge.

## 3. A test on every exterior completion

Here is how to use the switching families of [MatchingTails](MatchingTails.md) when they occur on the smaller shore. Write $q=\lfloor\sigma b/\log b\rfloor$. Suppose the bonus $M(a+b)-M(a)-M(b)$ is at most $a+k$ in the range of (1). In any extremizer $K$ at $a$, fix an induced matching of size $h\le q$. Choose one endpoint per edge and an independent completion by a set $S$ outside the endpoints, giving size $a-d$. Then the opposite endpoints admit a matching into $S$ of size at least
$$
                               h-k-d.                               \tag{2}
$$
Indeed for any subset $U$ of opposite endpoints, add $U$ and remove $N(U)\cap S$. The result has maximum degree at most one, with $|U|$ edges. Thus $|U|-|N(U)\cap S|\le k+d$ by (1). Apply Hall with $k+d$ dummy vertices. This uses each completion separately. No common choice of $S$ across words follows.

In fact maximizing $h-d-\nu$ over all these data, with $\nu$ the matching size into $S$, gives **exactly** $\eta_q(K)-a$. The upper bound follows by the same deletion using a subset attaining the Hall deficiency. For equality take the edges of an optimal induced subgraph and its isolates as $S$. Then $\nu=0$. One can also start with a larger matching and fix the other chosen endpoints as part of $S$ when testing a submatching.

For example if $k=1$ and $q\ge2$, each maximum independent set has at most two outsiders with a unique neighbour in it. Two such outsiders with the same neighbour could replace it together by triangle-freeness. Two nonadjacent ones with distinct neighbours would give two extra labels. Thus they form a clique of size at most two.

## 4. Price in one first failure

Let $G$ be four-clique-free of order $M(C)+e$, $e>0$, at the least failing cap $C$. Safe sets avoid bare edges and triangles. If deleting $Z$ leaves intrinsic safe rank at most $b=C-a$ in the range of (1), then
$$
                         |Z|\ge e+M(a)+D_q(a).                      \tag{3}
$$
This uses smaller-cap comparison on the actual remainder. For a separator leaving components of ranks $a_1,\ldots,a_p,b$ summing to $C$, put $b_i=b+\sum_{j<i}a_j$. Whenever each $(a_i,b_i)$ satisfies (1), telescoping and bounding each component by smaller-cap comparison give
$$
            |Z|\ge e+\sum_i D_{\lfloor\sigma b_i/\log b_i\rfloor}(a_i).
$$
The auxiliary Ramsey graphs need no identification with pieces of $G$.

The mechanism can pay an unbounded extra amount on inputs below Ramsey order. For $t$ disjoint pentagons use one edge and its remote point in each, giving $3t$ extra vertices at small-shore rank $2t$. The host can be $t$ disjoint squares and $t$ isolates. This exceeds the single-edge duplication count by $t-1$. It gives no lower bound on $D(2t)$ since the pentagons need not be order extremizers. The open issue is to force a surplus on actual extremizers or find a deletion violating (3). In particular the separated words alone do not control their exterior matching costs.

[Checks](square_composition.py) exercise simultaneous extensions including shared exterior contacts and compare the variational identity with direct optimization. These are finite checks of a paper argument.
