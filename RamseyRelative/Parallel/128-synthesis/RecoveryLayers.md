# Spending the order left after recovery

**Result.** At maximum order, a shared deletion pays both for rebuilding independent labels and for failures to include requests in one maximum. The two charges add even if they use the very same labels and contacts. There is no exact-recovery hypothesis.

For example, delete $k$ vertices from a graph of [maximum order](DistanceRecovery.md) $L(C)$ at safe cap $C$. Suppose the remainder $H$ contains $p$ labels at mutual distances at least four. Then
$$
 \boxed{\quad M(p)-2p+\delta(I)\le k.\quad}                          \tag{1}
$$
Here $I$ is the entire label set, $M(p)=R(3,p+1)-1$, and $\delta(A)$ is $C$ minus the largest size of an intrinsically safe selection in $H$ containing all of $A$. If at least $d+1$ of the labels individually have deficit at least $d\ge1$, then also
$$
 \boxed{\quad M(p)-2p+M(d)\le k.\quad}                               \tag{2}
$$
In particular the **remaining** budget $k-M(p)+2p$ bounds the joint deficit and controls the ordered individual deficits. Section 3 gives the simultaneous formula for arbitrary levels and groups. Section 4 gives a version for multiple short paths in the original graph.

## 1. A common graph for the two charges

Let $H$ be any four-clique-free graph of order $L(C)-k$ and safe rank at most $C$. All statements use its actual triangles and bare edges. A safe set contains neither. In the deletion application, every intrinsically safe set in the remainder is safe in the original graph. No equality of those two ranks is assumed. At the least failing cap use the unknown $L(C)>M(C)$, and at smaller caps $c$ use $L(c)=M(c)$.

Take any independent labels $I$, of size $p$, and put $V=V(H)-I$. Write $J(A)=N_H(A)$ for $A\subseteq I$. A request $A$ is legal if $J(A)$ is safe and every point bare-adjacent to a label in $A$ is isolated in $H[J(A)]$. Singletons are always legal. For any $A$ the number
$$
       \delta(A)=C-\max\{|T|: A\subseteq T,\ T\text{ safe in }H\}
$$
is nonnegative and nondecreasing under inclusion.

Use two disjoint triangle-free graphs of sites $P,Q$ with no edges between the graphs. Give each site a legal request, and require disjoint neighbourhood rows on adjacent sites. Nonadjacent sites may have identical rows. Write $D(U)$ for the union of requests of the sites in $U$. Require
$$
 \begin{array}{ll}
 |U|\le |D(U)| &\text{for every independent }U\subseteq V(P),\\
 |W|\le \delta(D(W)) &\text{for every independent }W\subseteq V(Q).
 \end{array}                                                        \tag{3}
$$
Then
$$
                  (|P|-p)+|Q|\le k.                                 \tag{4}
$$
Throughout, graph sizes denote vertex counts.

**Proof.** Replace $I$ by both graphs. Attach each site to its row in $V$. Site edges stay bare. There is no four-clique with a site since rows are triangle-free and adjacent sites have disjoint rows. All original bare edges on $V$ stay bare. A selected site excludes every original bare neighbour of its requests and prohibits every selected link edge at a requested label. This remains true if old marked edges lost their last tip on deleting $I$ and regained a tip on attaching a row.

For any safe output selection write $T$ for its old part in $V$ and $U,W$ for the selected sites of the two graphs. Put $A=D(U)\cup D(W)$. Then $T\cup A$ is safe in $H$ by independence of $I$ and the row test. Consequently
$$
 |T|+|U|+|W|\le |T|+|D(U)|+\delta(D(W))
                    \le |T|+|A|+\delta(A)\le C.
$$
The order bound proves (4). The first charge uses cardinality of the returned labels and the second uses the deficit of a selection through those labels. Adding the two request cardinalities instead would double-count labels.

## 2. Recovering several groups

Partition $I$ into groups $I_j$ of sizes $p_j$. Within each group require a legal union and pairwise disjoint label neighbourhoods. There is no such assumption across groups. For each group take a triangle-free graph of order $M(p_j)$ with a maximum independent set identified with $I_j$. Keep only its nonlabels as sites. A site requests its label neighbours. These requests are legal by restriction and adjacent sites have disjoint rows. For any independent set of sites, the labels it misses can join it in the template. Hence its size is at most the number of labels it requests. Taking the disjoint union over groups proves the first line of (3), as in [SafeNeighbourhood](SafeNeighbourhood.md). Thus we have the base gain
$$
                         g=\sum_j(M(p_j)-2p_j).
$$
For any legal request $A$, even one cutting across groups, take $\delta(A)$ isolated sites requesting $A$ as $Q$. This proves $g+\delta(A)\le k$ and gives (1) for a single group. At equality $k=g$, **every legal request in the pool occurs in an intrinsic maximum**, possibly a different maximum for each request.

## 3. Several levels of the deficit in one construction

For positive integers $h$ take any collection of legal requests of deficit at least $h$. Let $w(h)$ be the maximum number in such a collection with pairwise disjoint rows. For integers $d\ge1$ put
$$
 f(d,w)=\max\{|F|:F\text{ triangle-free},\ \alpha(F)\le d,\ \chi(F)\le w\}.
$$
Allow the empty graph. In particular $f(d,0)=0$, $f(d,1)=d$, $f(d,2)=2d$ by a matching, and $f(d,w)=M(d)$ when $w\ge d+1$. Indeed a triangle-free graph of independence number $d$ has maximum degree at most $d$, so greedy colouring suffices.

For every sequence of integer levels $0=h_0<h_1<\cdots<h_l\le C$,
$$
           \boxed{\quad g+\sum_{j=1}^l f(h_j-h_{j-1},w(h_j))\le k.\quad}       \tag{5}
$$
For layer $j$ take a graph attaining the indicated $f$. Give each colour one request of deficit at least $h_j$, with disjoint rows for different colours in that layer. Use the disjoint union of the layers as $Q$. If an independent site selection has highest occupied layer $j$, its size is at most $\sum_{i\le j}(h_i-h_{i-1})=h_j$. Its request union has deficit at least $h_j$ from a single site of that layer. This verifies (3) without summing individual deficits. It allows the same request and the same physical contacts to be used in many layers.

Taking a single interval gives (2). For a simple two-level consequence, if the two largest individual deficits on a group are $a\ge b$, then $g+a+b\le k$. Use a matching on $2b$ sites followed by $a-b$ isolated sites, dropping zero layers. More generally the best sum in (5) can be obtained by a longest path on increasing integer levels. No monotonicity of Ramsey jumps enters.

## 4. Short paths and a shared deletion

For an independent $I$ in a maximum-order graph, let $X$ be any set outside $I$ meeting the interior of **every** path of length two or three between different labels. In $H=G-X$ the neighbourhoods of labels are disjoint and anticomplete, hence jointly legal. Consequently (1) holds for every such $X$ with $k=|X|$. If only paths within groups are covered, the grouped gain still applies to every legal request, in particular to any one group. A joint deficit bound for the whole pool by this step requires legality across groups as well.

For instance, suppose each pair in a pool requires several paths to be cut, but a single set of $M(p)-2p+s$ points meets all these paths together. The remainder has a safe selection of at least $C-s$ points through the entire pool. For $M(d)>s$, at most $d$ labels can individually fail to occur at size $C-d+1$. For $s=0$ this gives the full common maximum, including when many paths were cut. For $p=2$ the base gain is one, recovering the inclusion part of [TightOrderRequests](TightOrderRequests.md) without its avoidance refinement.

The theorem also applies when paths remain, provided the actual row conditions in section 2 hold. It leaves open whether a useful pool and shared deletion violating (5) must occur in the concentrated first failure.

## 5. Why one cannot sum the deficits

Use the [common-request control](CommonRequests.md#5-why-the-ramsey-scale-is-sharp-for-these-sites). Take $p\ge2$ independent roots with $d+1$ private leaves each, plus $d(p-1)$ points each adjacent to every leaf. There are no other edges. The leaves give cap $C=p(d+1)$. Every nonempty set of roots has deficit exactly $d$, since using the extra points forbids all leaves and taking all roots with all extra points attains $C-d$. Without extra points each selected root costs $d$.

In the first graph of sites for the whole group there is an independent set of $p$ sites requesting all roots. Indeed in the template attach a vertex to the independent label class. Ramsey order forces an independent $(p+1)$-set using the new vertex, so there are $p$ independent nonlabels, necessarily requesting every label. Thus with the extra points selected the first graph can use all $p$ of these sites. A second graph of $d$ isolated sites requesting roots can use all $d$ at the same time. Allowing even $d+1$ independent sites there would exceed the cap, despite the apparent sum $pd$ of the singleton deficits.

[Checks](recovery_layers.py) test the common output, the excessive sum and the treatment of marked contacts. The bounds are paper proofs and use no fixed cap.
