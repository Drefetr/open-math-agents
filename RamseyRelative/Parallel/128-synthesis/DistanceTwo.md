# Opening a whole vertex at a distance-two obstruction

This continues [FullySharp](FullySharp.md), using the [joint-repair base](https://github.com/Drefetr/open-math-agents/tree/6c673c32fa0c636a110600bbd9a2e112e86d5bea/RamseyRelative/JointRepair) and [the synthesis](https://github.com/Drefetr/open-math-agents/blob/0250103d10c8c8eb9f7215ce2d6e923af1f5230b/RamseyRelative/Parallel/128-synthesis/Bridge.md). These are paper proofs.

**Result.** Opening a whole vertex removes the one-list distance-two obstruction. In fact any three intrinsic tops admit one simultaneous independent row. At four, the first remaining obstruction forces four disjoint sets of endpoints of supported edges. Every choice of one supported link edge from each must induce a triangle-free eight-vertex graph of independence number three. Even the vertices outside the link must pass the simultaneous domination tests below. No first-failure example is claimed.

## 1. An unbounded change of bare contacts

Let $G$ be a finite simple $K_4$-free minimum-marked first failure of order $M(C)+1$, with $S(G)\le C$. A safe set contains no triangle and no bare edge. Here $M(C)=R(3,C+1)-1$ and $\Delta_j=M(C)-M(C-j)$. Assume every triangle is sharp, meaning that it is the sole triangle in a bare-edge-free $(C+1)$-set. All vertices have degree at most $C$, since an entire neighbourhood is safe. We use the inherited $C\ge13$ and [four-point step](../111-synthesis/Bridge.md) only for order payments.

Take **any** vertex $v$ incident to a mark, and put $R=G-v$ with witnesses recomputed. Remove all spokes of $v$, even those originally bare. The resulting excesses are exactly $v+T$ for intrinsic safe $C$-sets $T$ of $R$, called tops below. Indeed restriction cannot increase the cap. The isolated $v$ is at infinite distance from each member of $T$. No former distance-two protection can block the individual candidate pairs $vx$.

Reattach $v$ by an arbitrary independent row $I$ of $R$. This gives an equal-order strict mark reduction at cap $C$ precisely when $I$ meets every top. All new contacts are bare. Thus in a first failure no such transversal exists. This is one joint decision on the actual remainder. The number of old bare edges released is not bounded by a constant.

**Which sharp witnesses enter the lists?** If $vab$ has witness $P+v+a+b$, then $P+a+b$ is a top of $R$ exactly when $ab$ has another tip. No other selected edge could have lost a witness at $v$, since that would give another triangle on the original selection. Conversely every top of $R$ missing the original bare neighbours of $v$ must contain a link edge of $v$ supported inside $R$, or $v$ could join it in $G$. These facts put actual support conditions on the lists. Testing only sharp witnesses would omit other possible tops.

## 2. Every three lists admit a simultaneous repair

The link $L=G[N_G(v)]$ is triangle-free. Every top contains either a bare neighbour of $v$ (an isolated vertex of $L$), or both ends of some link edge. Thus choose a singleton or edge in each list. Isolated singletons can always be included. It suffices to prove that any three edges in a triangle-free graph admit an independent set of representatives. Representatives may coincide.

If two edges meet, take their common vertex and an endpoint of the third missing it, unless the third is already met. Triangle freedom ensures the choice. With three disjoint edges, the cross edges between any two pairs form a matching. There are eight endpoint selections, and each cross edge forbids two. If no two pairs have a full cross matching, at most six selections are forbidden. Otherwise label the first two pairs $a_0,a_1$ and $b_0,b_1$ so that the cross edges are $a_0b_1,a_1b_0$. For both compatible choices $a_i,b_i$ to fail, they must see different endpoints of the third pair, one each. Also $a_0,a_1$ must see different endpoints. Thus $a_0,b_1$ see the same endpoint, a triangle.

Consequently even the two-list common-centre obstruction of [FullySharp §2](FullySharp.md) disappears when the entire pivot is opened. The three-list rule is local. It need not solve a fourth demand.

## 3. The first surviving configuration

Take an inclusion-minimal insoluble family of tops, where a solution is an independent row anywhere in $R$. Its size $m$ is at least four. Suppose $m=4$ and put $U_i=T_i\cap N_G(v)$.

* No $T_i$ contains a bare neighbour. Such a point can accompany the representatives of the other three lists in the link. Thus each $U_i$ contains a link edge, and every link edge within it has a surviving witness in $R$ by intrinsic safety.
* Let $W_i$ consist of the nonisolated vertices of $L[U_i]$. The $W_i$ are pairwise disjoint. Suppose $x$ belongs to two of them. Choose an edge in each of the other two lists. If either is already met by $x$, finish with the other. If both meet $N_L(x)$, this neighbourhood itself is independent and hits the four lists, since $x$ has a neighbour in each of the first two traces. Otherwise one edge misses $N_L(x)$ completely. Choose a nonneighbour of $x$ on the other edge and then an endpoint on the untouched edge compatible with that choice. Reuse a representative if it belongs to both. This gives a solution in every case. This argument does not assert disjointness of isolated contacts.
* Choose **any** edge from each $L[U_i]$. The eight endpoints induce a triangle-free graph $K$ with a perfect matching and $\alpha(K)=3$. Indeed four independent vertices would meet all four matching edges, while §2 supplies three. Every degree in $K$ is two or three. A neighbourhood is independent, and a vertex of degree at most one would have at least six nonneighbours other than itself, containing three independent points by the elementary six-vertex Ramsey bound. In particular $v$ has at least eight marked neighbours.
* For each $i$ and each independent choice $J$ of representatives on the other three edges one has
$$
 J\cap T_i=\varnothing,\qquad T_i\subseteq N_R(J).
$$
Otherwise the row already works or can be completed by a point of $T_i$. This is a test on the **whole** top, not just the eight endpoints. In particular every vertex of $T_i$ must meet every one of those triples. Also any $x$ in three lists must see the entire fourth list. It has degree $C$ and misses $v$, since neighbourhoods are safe. All vertices with that same neighbourhood in $R$ are nonadjacent twins and occur together in any top containing one, by maximality.

The eight-vertex link condition is attainable as an abstract obstruction to the representative argument. On a cycle of length eight add the four antipodal edges and take these as the four requests. There is no triangle, and every independent four-set on the cycle would be alternating and contain antipodes. Independent triples exist. This is a local pattern, with no assertion that it extends to the four intrinsic tops of a first failure.

For $m>4$ any independent row hitting all but one list must avoid and dominate the last. In particular each list is dominated by some independent set of at most $m-1$ vertices, by minimality. If a row hits all except two lists, their remaining options outside its open neighbourhood must be disjoint and completely joined, or the row can be completed. These statements allow representatives outside the link. A pivot of marked degree below eight requires $m\ge5$.

## 4. Separator recovery and simultaneous tests

For any independent $I$ of $R$ place
$$
 Q_I=\{v\}\cup I\cup N_R(I).
$$
Every selection off $Q_I$ can take all of $I$ in the original graph. A paid step follows if $|Q_I|\le\Delta_{|I|}$ and $I$ is nonempty. One may drop $v$ from this price if it has no contact with $I$. In particular a class of $t$ twins with one common full neighbourhood in $R$ as above has $C+s\ge1+\Delta_s$ for every $1\le s\le t$. Hence $t\le\lfloor(C-1)/3\rfloor$ by taking $s=\lceil C/3\rceil$ if possible and using the four-point step.

There is a distinct recovery test on the family of all tops. Every transversal $Y$ of the tops of $R$, with no independence requirement, has
$$
 |Y|\ge\Delta_1 .
$$
Otherwise deleting $v$ and $Y$ gives cap at most $C-1$ at price at most $\Delta_1$. More generally the family of intrinsic $(C-j+1)$-sets in $R$ has transversal number at least $\Delta_j$ by the same argument. Thus even when four lists alone defeat an independent row, the host has to supply all the additional selections required by the unrestricted transversal tests. For example a three-point transversal of those four lists must miss another top.

**Repeated opening.** One can open any set $P$ containing a marked endpoint, keeping $G-P$ and installing a triangle-free graph $F$ on $P$ with independent rows in $G-P$ disjoint across site edges. For every independent $B\subseteq P$ the row union must hit all intrinsic $(C+1-|B|)$-sets of the fixed exterior. This is exact for the cap by projection, with a zero-size demand impossible to hit and $|B|>C$ forbidden. In particular for two adjacent sites one needs two disjoint independent transversals of the same exterior tops. If they exist the order is unchanged and marks decrease. This condition has to fail for every such pair in a first failure. The row choices are simultaneous and never imported from a smaller-cap extremizer.

The large protective family of [FullySharp §4](FullySharp.md) is also beaten directly by a one-vertex row. Open a marked core vertex. Every exterior top must contain the entire independent absorber group $I$ of that construction. Indeed a selection using its opposite group $Q$ cannot use $I$ and must still attain the old base cap alongside all of $Q$, which sees every base vertex. Without $Q$ all of $I$ is needed by the base cap. Thus a single neighbour in $I$ suffices.

## 5. Remaining implication

The original single distance-two excess is gone in this edit. The first unresolved obstruction is simultaneous failure on at least four tops **for each marked pivot**, with the supported eight-end configuration and the outside domination tests when four suffice. Larger minimal families need not contain a four-list obstruction. The full separator inequalities, sharp exchange paths and repeated-opening tests apply to the same graph. I have no realization of this system at first-failure order and no proof of unrestricted descent.
