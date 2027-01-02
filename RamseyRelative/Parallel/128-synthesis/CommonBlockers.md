# A common set of blockers for every return through an opening

[JoinedPrices](JoinedPrices.md) bounded recovery by two fixed tables at record caps. Here the opening is small, but **all** safe references in it can be used simultaneously, with the exact conditional rank through each reference and all choices of projections. There is no record assumption or bound on copy multiplicities. The limitation comes from a set of real blockers which can be extended arbitrarily in the relaxed test. They need not coexist safely.

## 1. The strongest mixed test used here

Fix a four-clique-free maximum-order graph $G$ at a least failing cap $C$, with $n=L(C)>M(C)$ and $B_d=n-M(C-d)$ for $1\le d\le C$. Here $M$ is maximum triangle-free order at the indicated independence cap. Safety forbids bare edges and triangles. Write $D$ for a deletion of size $k>0$, $U=V(G)-D$, $s$ for intrinsic safe rank on $U$, and $z=C-s$. Use $k<C$, so $M(z)\le k$ by smaller-cap comparison if $z>0$, and $s\ge C-k$.

For every originally safe $J\subseteq D$ define
$$
 d_J=C-\max\{|S-J|:J\subseteq S,\ S\text{ originally safe}\}.
$$
This includes the size of $J$ and its entire conditional deficit. Take every original forbidden clique in $J\cup U$ meeting both sides. Keep its trace on $U$, **discarding any trace already unsafe in $G[U]$**. Call this family $E_J$. These traces are singletons or pairs. For $X\subseteq U$ let $\tau_J(X)$ be the minimum number of vertices hitting every trace contained in $X$.

Call $T\subseteq U$ passing if
$$
                  |T|-\tau_J(T)\le C-d_J
                    \qquad\text{for every safe }J\subseteq D.       \tag{1}
$$
Every intrinsically safe $T$ passes. After deleting a cover the remainder can accompany $J$. Conversely (1) tests the largest subset missing all retained traces for each $J$, without testing the internal safety of $T$. This last distinction is essential.

This includes every fixed projection in [TwoTables §1](TwoTables.md) with $Y,B\subseteq D$ and $Y$ safe with every intrinsic selection on $U$. Indeed for $J=Y\cup J'$ with $J'\subseteq B$, no retained trace arises through $Y$ alone. The projected neighbours of $J'$ hit the retained traces. Thus (1) implies the table inequalities, including for every subreference, and any valid lower prices on $d_J$. Using fewer references or a weaker conditional bound can only enlarge the passing family. References overlapping $U$ and checks using conflicts internal to $T$ are separate.

## 2. Compressing the witnesses simultaneously

**Theorem.** There is $W\subseteq U$ such that
$$
                   \tau_J(W)\ge d_J-z\qquad\text{for all safe }J.   \tag{2}
$$
For $k^3\log^2(2C)=o(C)$ we can take $|W|=o(C)$. Every $s$-set containing $W$ then passes, however its remaining vertices are chosen.

Here is a finite version. Ignore $J=\varnothing$. Let $R$ bound all $d_J$, for example the largest $d\le C$ with $B_d\le k+kC$. Choose an integer $L\ge1$ and $0<p\le1$ such that for $L<d\le R$,
$$
     p\,[B_d-k-2k(d-1)]\ \ge\ 2d+8(k+2).                           \tag{3}
$$
Then one may use
$$
 |W|\le k(2R+2L+2L^2)+\binom{k}{2}L+2pkC.                         \tag{4}
$$
Alternatively if $L\ge R$ the sampling term can be omitted.

**Two lower bounds.** For any nonempty safe $J$ put $d=d_J$. A maximum intrinsic selection on $U$ gives $\tau_J(U)\ge d-z$. Moreover
$$
                       B_d\le k+\tau_J(U).                          \tag{5}
$$
Indeed delete $D$ and a minimum cover. Every intrinsically safe selection remaining can take $J$ back in the original graph, since discarded traces were already impossible on $U$. Smaller-cap comparison gives (5). All traces lie in the union of the original neighbourhoods of $J$. Each neighbourhood is safe by four-clique-freeness and support at its centre, so $\tau_J(U)\le kC$. This justifies $R$.

**Small demands.** Split the traces into $k$ families $H_i$ arising through just one deleted vertex $i$, and sets $P_{ij}$ of singleton points arising through two deleted vertices $i,j$. A reference takes the union of its constituent families. For each $H_i$ greedily pack disjoint traces, stopping at $\max(R,L)$ or exhaustion. Keep their vertices. If at least $L$ traces were packed, they alone witness every demand up to $L$ through $i$. Otherwise the packed vertices form a cover $Z_i$ of size at most $2L$. For each $v\in Z_i$ keep up to $L$ distinct neighbours outside $Z_i$ in its pair traces, keeping all if fewer exist. For each $P_{ij}$ keep up to $L$ of its points by the same convention.

Now any cover of size less than $L$ of the retained traces for $J$ covers the full family. In the unsaturated case an omitted edge must touch $Z_i$ and its endpoint there must have $L$ retained alternatives if the other endpoint was omitted. Missing that endpoint costs at least $L$. Singletons in $H_i$ are already in $Z_i$, and a truncated pair family itself forces $L$ hits. This proves (2) for $d\le L$ by the first lower bound. The retained order is bounded by the first two terms of (4).

**Large demands.** For $d>L$, if any constituent packing has at least $d$ traces we are done. Otherwise they are all maximal and their endpoints cover the one-vertex families at cost at most $2k(d-1)$. Hence by (5) the union of the $P_{ij}$ for this $J$ has at least $B_d-k-2k(d-1)$ distinct points. Sample the union of **all** pair families independently at rate $p$, once. The expected sample size is at most $pkC$. For this $J$ the expected count $\mu$ is at least the right side of (3). The probability of fewer than $d$ hits is at most $\exp(-\mu/8)$ by the binomial lower tail. The sum over at most $2^k$ references is below $1/2$. With probability at least $1/2$ the sample size is at most $2pkC$ by Markov. Thus one sample works simultaneously. Every sampled singleton in a reference is compulsory. This proves (4).

**Scale.** Write $\lambda=\log(2C)$. By disjoint union and [classical Ramsey growth](https://arxiv.org/abs/1302.6279), $B_d\ge M(d)\ge a d^2/\lambda$ for an absolute $a>0$. Hence $R=O(\sqrt{kC\lambda})$. Take $L=\lceil(C\lambda)^{1/3}\rceil$ and $p=K\lambda/L$ for a sufficiently large absolute constant $K$ and large $C$. The hypothesis gives $k\lambda=o(L)$. Thus for $d>L$ the expression in brackets in (3) is at least $ad^2/(2\lambda)$, which suffices. In (4) the terms $kR$, $kL^2$, $k^2L$ and $pkC$ are all $o(C)$.

## 3. Consequence for joined recovery at every cap

Start with the ground graph on $U$. Give labels any numbers of ordinary extra copies, with complete adjacency along old edges. Add arbitrary edges $Q$ among extra copies provided they remain bare in the output. Write $A$ for the extras, $A_T$ for those over $T$. Consider the sufficient certificate
$$
                 |T|+\alpha(Q[A_T])\le c\le C
                         \qquad(T\text{ passing}).                 \tag{6}
$$
It suffices because no new triangle uses an added edge, an output safe selection projects to an intrinsically safe set, and its extra vertices are independent in $Q$.

**Direct comparison.** Whenever $|W|\le 2s-C-1$, a nonempty layer satisfying (6) forces
$$
                       |U|+|A|\le M(c).
$$
This size condition holds throughout the asymptotic range above. First $s\le c$ by testing an intrinsic maximum. Take a maximum intrinsic selection $I$ in the induced copy layer, of size $q$. Its projection is intrinsically safe on $U$, since ground triangles lift and original bare edges remain bare. It is independent in $Q$ at the copy level. If $q>c-s$, prescribe any $c-s+1$ of these copies. Their labels together with $W$ occupy at most $s$ places. Fill to size $s$ arbitrarily in $U$. The resulting set passes by (2) and violates (6). Thus $q\le c-s$. Both $s$ and $q$ are positive and strictly below $C$. Apply smaller-cap comparison to the two actual induced graphs and disjoint union to get
$$
                    |U|+|A|\le M(s)+M(q)\le M(c).
$$

In fact the filling argument gives $\alpha(Q)\le c-s$ directly, without projecting an intrinsic maximum. Since $Q$ is triangle-free it alone bounds $|A|\le M(c-s)$. The intrinsic proof above shows the same conclusion when one tests only the counts $|I\cap A_T|$ for a single maximum $I$ instead of the entire independence term. That weaker bound need not certify the output cap.

## 4. What information a profitable argument must use

Suppose $A\ne\varnothing$, $s\le c$, and the proposed order exceeds $M(c)$. For $s<C$ the layer must have intrinsic rank greater than $c-s$ by the same comparison, and this is automatic if $s=C$. Fix any $c-s+1$ members of an intrinsic maximum in the layer. The whole family of $s$-sets through their labels and $W$ defeats the mixed certificate. If the output actually has cap at most $c$, **every one** of these completions must contain a bare edge or triangle inside $G[U]$. Otherwise take those originals and the prescribed copies. Their union is safe by complete blow-up and independence of the prescribed copies in $Q$.

Thus internal safety is a necessary source of information even after using the complete conditional return curve of the deleted set. A large number of incompatible projected matchings alone cannot resolve this obstruction. The theorem says nothing against a construction that verifies the actual internal conflicts, uses overlapping surviving references, or modifies contacts to originals. In particular $W$ itself may already contain a conflict.

## 5. Safe blockers can still give a false excess

Take a complete tripartite graph with part sizes $a\ge b$, $b$, $b-k$, where $b>2k>0$. Delete $k$ vertices of the last part. All edges remain marked, and the original and surviving caps are $C=s=a+b$ since a safe set meets at most two parts. For any nonempty deleted reference $J$ the largest original safe set through it has size $a+b-k$. Thus $d_J=k+|J|$. The retained traces are exactly the pairs between the first and second parts.

Choose $2k$ points from each of the first two parts to form $W$. This is intrinsically safe and meets (2) since the complete bipartite trace graph on it has cover number $2k$. In fact (2) requires this many points in each part. Add $2k$ ordinary copies at any surviving label of the last part. The resulting sizes are $a,b,b$, so order rises by $k$ from the original and cap stays $C$. For $4k+1\le s$, every $s$-set through $W$ and that label passes (1), yet each contains a triangle through the label. The controls can have $k$ unbounded with $k^3\log^2(2C)=o(C)$. They are below first-failure order.

[Finite checks](common_blockers.py) test exact conditional prices, simultaneous compression, projections and completions. This is a paper result.
