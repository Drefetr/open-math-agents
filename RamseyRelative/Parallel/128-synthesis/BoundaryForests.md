# Compressing a bare boundary by simultaneous requests

**Result.** At a return cut with bare boundary contacts, deleting old vertices can make several boundary rows jointly independent. We give an exact formula for the number of new sites justified by matching the missed rows against the roots. For a single root this is a graphic rank. For any number of roots a uniform version is a partition minimum. These give smaller-cap reductions even when every boundary vertex has a bare root neighbour, the case left aside in [the live boundary test](LiveBoundary.md).

## 1. What one selection pays for

Use [one first failure](StructuralGuide.md) of order $M(C)+1$, with $M(k)=R(3,k+1)-1$. A safe set avoids triangles and bare edges. Take independent roots $A$ of size $a=C-k$, $0<k<C$, and an old part $W$ disjoint from $A$ on which every intrinsically safe selection takes back $A$ in the original graph. Write $\ell=M(k)-|W|\ge0$.

Take any independent $U$ outside $A\cup W$. For each $z\in U$ write $D_z=N_G(z)\cap A$ and $R_z=N_G(z)\cap W$. The [confinement case](TightBoundary.md#4-confinement-of-the-marks) has only bare contacts at these vertices, so its individual rows are independent. The proof works with arbitrary original contacts by avoiding entire neighbourhoods.

Choose any $X\subseteq W$, put $P=W-X$, and abbreviate unions of rows and root lists by $R(B),D(B)$ for $B\subseteq U$. For $T$ intrinsically safe in $G[P]$ set $L(T)=\{z\in U:R_z\cap T=\varnothing\}$. Then
$$
 k-|T|\ \ge\ h(L(T)),\qquad
 h(B)=\max_{Y\subseteq B}(|Y|-|D(Y)|)=|B|-\nu(B,A).                 \tag{1}
$$
Here $\nu$ is the matching number along original contacts. Indeed $T$ remains safe in $G[W]$, so it can take all roots. For each $Y$ in the maximum remove $D(Y)$ and insert $Y$, which has no contacts to any retained vertex. Apply the original cap, then Hall's deficiency formula. In particular (1) uses one old selection for all the missed rows.

## 2. An exact compression formula

Call $B\subseteq U$ compatible when $R(B)-X$ is independent. For any list of compatible groups $B_i$ (repetitions allowed), add independent sites to $G[P]$, site $i$ joined exactly to $R(B_i)-X$. These contacts are bare. The old intrinsic conflicts are unchanged.

The exact test for justifying all site counts by (1) alone is
$$
 \#\{i:B_i\subseteq S\}\le h(S)\qquad(S\subseteq U).                \tag{2}
$$
Equivalently, for **every** $D\subseteq U$ matchable into $A$, the lists $B_i-D$ admit distinct representatives simultaneously. Indeed (2) is equivalent to $|I|\le h(\bigcup_{i\in I} B_i)$ for every sublist $I$, by monotonicity. The right side is the minimum size of that union after removing any matchable $D$, giving exactly Hall's test. The representatives may change with $D$.

Let $\mathcal F_X$ be the inclusion-maximal compatible groups. Define
$$
 p(X)=\max\left\{\sum_{B\in\mathcal F_X} n_B:
 n_B\in\mathbb Z_{\ge0},\quad
 \sum_{B\in\mathcal F_X:B\subseteq S}n_B\le |S|-\nu(S,A)
 \quad(S\subseteq U)\right\}.
$$
This is exact for (2) since enlarging a group to a compatible superset only helps. Some $S$ may never occur as $L(T)$, so the construction can outperform this certificate. Every safe output selection has at most $h(L(T))$ sites by (2). Its order as a selection is at most $k$ by (1). Smaller-cap comparison on the whole output gives
$$
                         p(X)\le\ell+|X|.                          \tag{3}
$$
This uses the actual graph on $P$, including every internal mark surviving the deletion. In particular there is no need for a boundary vertex that avoids the roots.

One can minimize the deletion for a prescribed list satisfying (2). Let $F$ be the union of the edge sets $G[R(B_i)]$. Compatibility is exactly a vertex cover of $F$, so
$$
                  \tau(F)\ge \#\{i\}-\ell.                         \tag{4}
$$
This tests arbitrary lists simultaneously, with each deleted old point paid for once.

## 3. A partition formula for several roots

Suppose $|D(U)|\le b$. Use the weaker allowance $(|S|-b)_+$ in (2). This is exact for the matching allowance when every label sees the same $b$ roots. Form the hypergraph $\mathcal H$ of all compatible $(b+1)$-subsets of $U$. The maximum number of sites with this uniform allowance equals
$$
 \min_{\mathcal P}\sum_{Q\in\mathcal P}
                    \left(\left|\bigcup_{e\in Q}e\right|-b\right),   \tag{5}
$$
where $\mathcal P$ partitions the **edge set** of $\mathcal H$ into nonempty parts. An empty hypergraph gives zero.

Here are details including why larger groups do not improve this answer. A set $I$ of hyperedges is feasible exactly when $i(S)=|\{e\in I:e\subseteq S\}|\le |S|-b$ for $|S|\ge b$. Take an inclusion-maximal feasible $I$. Call a set of size at least $b+1$ tight when equality holds. Every hyperedge lies in a tight set, either itself if selected or by failed insertion. Two tight sets meeting in at least $b$ points have tight union, by supermodularity of $i$ and feasibility on the intersection. Thus maximal tight sets overlap in fewer than $b$ points and each hyperedge lies in just one. For $b=0$ all tight sets merge.

Every compatible group of size at least $b+1$ also lies in a single maximal tight set. Its $(b+1)$-subsets are joined by one-point exchanges and consecutive subsets share $b$ points. Smaller groups cannot supply a site. Hence any feasible list has at most $\sum_S(|S|-b)=|I|$ sites, summed over maximal tight sets. Partition the hyperedges by those sets. Each tight set is the union of its selected edges, since an unused point could be removed in violation of feasibility. This partition gives $|I|$ in (5), and every partition bounds $|I|$ from above by feasibility on each part's union. This proves (5) and justifies greedy insertion.

## 4. One root and a common forest

For one unmarked root $r$ take $U=N_G(r)$, $W=V(G)-(\{r\}\cup U)$. First assume $U$ consists of unmarked vertices too. The slack is $\ell=|U|-\Delta_1(C)$. Join two labels in $K_X$ when their rows together are independent after $X$. All single rows are independent. Formula (5) becomes
$$
           |U|-\operatorname{components}(K_X)\le |X|+\ell,          \tag{6}
$$
including isolated vertices. Indeed the feasible pairs are exactly forests. Equivalently, for **every forest** on $U$ the union of all old edges running between rows at its pairs has cover number at least the forest size minus $\ell$. Arbitrary forests can charge several centres together.

To recover the [pentagon test at a root edge](ExteriorEdges.md#4-a-disjoint-path-theorem-for-every-two-vertices), take all substars at $z$. Route from each other label $j$ through $R_j-R_z$, then across an old edge to $R_z$, with unit vertex capacities throughout. An edge from $R_j$ to $R_z$ cannot start in $R_z$ by independence. A vertex cut removing some labels and leaving $J$ must cover every old edge of the substar on $J$. By (4) the cut costs at least $|U|-1-|J|+|J|-\ell=\Delta_1(C)-1$. Integral flow gives the required paths with distinct labels. Closing each through the root and $z$ gives the pentagons.

For an unmarked root with marked neighbours the same count holds with a pair eligible only when both rows, including their internal edges, are jointly independent after deletion. The cover formulation then includes the internal edges as well.

## 5. Why separate stars lose information

Take $t\ge2$ disjoint pairs of labels $a_i,b_i$, all adjacent to one root. In $W$ put a star with centre $x$ and leaves $y_i$. Include $x$ in every $a_i$ row and $y_i$ in the $b_i$ row. For every unordered pair of labels from different pairs add a fresh isolated edge of $W$ with one end in each respective row. Put in exactly these row contacts. The resulting graph is triangle-free.

Write $m$ for the number of fresh edges and $k=m+t$. The old independence number is $k$ and the full independence number is $k+1$. To see the upper bound, selecting a nonempty label set $S$ excludes the root and costs one old point for each cross-pair of selected labels from distinct pairs. If $S$ meets at least two pairs this complete multipartite graph is connected, costing at least $|S|-1$. Within one pair the only extra case is taking both labels, which costs at least one leaf. The root and an old maximum attain equality.

Every root edge has $2t-1$ internally disjoint pentagons, using the star edge for the partner label and fresh edges for all other labels. Yet deleting just $x$ makes every partner pair compatible. The matching of these $t$ pairs is a forest, yielding $t$ sites for one deletion. Equivalently the example itself constructs a triangle-free graph of rank at most $k$ on $|W|+t-1$ points, proving $\ell\ge t-1$. The gap is in the local tests at zero slack. The example fails the full order hypothesis.

[Checks](boundary_forests.py) compare the matching and partition formulas and verify the control. The remaining obstruction is a concentrated boundary whose row conflicts survive every affordable compression. The argument does not show that some root cut must violate (3).
