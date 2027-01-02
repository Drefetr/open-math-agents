# Returning records without clearing their neighbourhoods

The neighbourhoods in [HubRecords](HubRecords.md) separate records during their construction. **Once the records are found, restore the neighbourhoods.** We give an exact deletion price for a uniform direct return. Losing the first point of a record has a certificate on at most eight exterior vertices including support. The test also allows a prescribed total loss spread arbitrarily across records.

At Ramsey order an arbitrary grouping of the records must sustain many physically disjoint certificates. Each one simultaneously blocks **every vertex** of the group in a common intrinsic near-maximum. A control has an exact cap drop with no neighbourhood deletion, although no fixed nonempty return anywhere can be made within the same budget.

## 1. Opening only the records

Use a four-clique-free graph $G$ of safe cap $C$ and order $N$. A safe set excludes triangles and bare edges. Let $W$ be a union of pairwise anticomplete records, each an originally bare edge or an induced diamond (two triangles with a common edge). In HubRecords this separation holds for any run with all owners in one independent pool. Use $H=G-W$ with **all** other vertices restored, regardless of construction costs. In particular one need not pay the initial hub deletion or keep its degree restriction.

A record $i$ on $W_i$ has original rank $g_i=1$ or $3$, respectively. Put $g=\sum_i g_i$. For intrinsically safe $T$ in $H$ define
$$
 r_i(T)=\max\{|A|:A\subseteq W_i,\ T\cup A\text{ safe in }G\},
 \qquad l_i(T)=g_i-r_i(T).
$$
The exact number of points returnable with $T$ is $\sum_i r_i(T)$ by anticompleteness. Each rank is antitone under enlarging $T$. All original tests retain the actual witnesses in $G$. For a diamond with spine $ab$ and tips $x,z$, the two rank-three alternatives are $\{x,z,a\}$ and $\{x,z,b\}$.

## 2. A bounded transversal for a prescribed total loss

Fix $0\le s<g$. For record $i$ and threshold $1\le h\le g_i$, list its originally safe subsets of size $g_i-h+1$. To certify $l_i(T)\ge h$, every listed subset must fail. For each choose one original forbidden clique in its union with $T$. The clique must cross, and contributes only its one or two exterior vertices. Use the union of these exterior vertices as the local witness. For $h=1$ this costs at most four exterior points by the two full alternatives. For $h=3$ it costs at most eight by the four singletons of a diamond. For $h=2$ at most six suffice if blockers are reused. Indeed, if at most one vertex can join $T$ alone, take witnesses excluding three vertices individually. Otherwise the two or three available vertices must form a clique, since a nonadjacent pair could return. Pay at most two points per excluded vertex and one point of $T$ tipping each available pair. This costs at most five points. Use just these bounded choices in the definition below.

Choose distinct records with positive thresholds totalling $s+1$. Take their local witnesses together, requiring that their union $X$ is intrinsically safe in $H$. For each edge in $H[X]$ choose one supporting tip in $H$. Use as a hyperedge the union of $X$ and these tips. Include all choices, giving a family $\mathcal F_s$. Its rank is at most
$$
               u+\lfloor u^2/4\rfloor,\qquad u=4(s+1),               \tag{1}
$$
since $X$ is triangle-free. Indeed on each edge the endpoint degrees in $X$ sum to at most $|X|$, so summing and applying Cauchy gives $4e(X)\le |X|^2$ when there are edges. For $s=0$ this gives rank eight.

**Exact price.** For any exterior deletion $Y$,
$$
 Y\text{ hits }\mathcal F_s
 \quad\Longleftrightarrow\quad
 \text{every intrinsic safe }T\text{ of }H-Y
       \text{ admits at least }g-s\text{ returns in }G.               \tag{2}
$$
If a hyperedge survives, its $X$ is still intrinsically safe. All its required edges retain the chosen tips. Every rejected option still fails in $G$, so $X$ itself prevents the guarantee. Conversely a failing $T$ has losses summing to at least $s+1$. Allocate that many units within the losses and choose the witnesses in $T$. Their union remains safe in $H-Y$ and every edge has a tip there, giving a disjoint hyperedge. This also proves that imposing joint support only within each record separately could result in overcharging.

With $M(j)$ triangle-free Ramsey order at independence at most $j$, put $B_j=N-M(C-j)$. At a least failing cap, $N>M(C)$ and smaller-cap comparison gives the actual reduction test
$$
                  |W|+\tau(\mathcal F_s)\ge B_{g-s}.                 \tag{3}
$$
A violation leaves the induced graph $H-Y$ at cap at most $C-g+s$ above its Ramsey order. Exactness in (2) concerns the uniform direct return, not the minimum deletion for the cap drop alone. A short $T$ can fail (2) without threatening the cap. In particular one can restrict the test for a cap drop to supports extracted from sufficiently large survivors, though their short witnesses need not extend after a deletion.

**Sharpness of (1).** Put $k=s+1$. Use $k$ anticomplete diamonds as records. In the exterior take a complete bipartite graph with $2k$ vertices on each side. Give each edge its own private exterior tip adjacent only to its endpoints. Assign the edges of a perfect matching bijectively to the $2k$ spine endpoints of the records. Each spine endpoint is adjacent to both ends of its assigned edge and to no other exterior point. The only triangles touching the records are the two per diamond and one per assigned edge, and the graph is four-clique-free.

Both tips of every diamond always return, so each record loses at most one point. Losing that point requires both assigned edges present in the exterior selection. To lose $k$ points therefore requires all $4k$ bipartite vertices together. They are intrinsically safe in the exterior exactly while every private tip survives, since the record vertices are gone. Hence the unique minimal support uses all $4k+4k^2$ exterior points. Even though each record has constant size, the quadratic term cannot be dropped from this local witness formulation.

## 3. Full obstruction on prescribed groups

Partition the records into $b$ nonempty groups of at most $a$ records. Put $j\le\min(b,C)$, $j\ge1$. If $|W|+|Y|<B_j$, every intrinsic survivor of $H-Y$ of size at least $C-j+1$ must **completely block** at least $b-j+1$ groups. Complete blocking means that no single point of any record in the group can join the survivor. Otherwise choose one insertible point per unblocked group. These points coexist, contradicting the cap. At least one such survivor exists by smaller-cap comparison.

For a blocked group take one actual blocker per vertex, as in §2 at $h=g_i$. There are at most $8a$ exterior points and a total support size at most
$$
                         K_a=8a+16a^2.                              \tag{4}
$$
This certificate blocks every option of the group even if the ambient selection is later restricted to its witness points. It includes the tips for **all** edges between the witness points, also across different records. In particular a triangular blocker $xuv$ of a record vertex supplies an actual diamond $xuvz$ with $z$ in the exterior and $xz$ absent. A repeated $z$ within this certificate is allowed.

**Simultaneous allocation.** After any preliminary exterior veto $Y_0$, let $r$ be a positive integer with
$$
                   |W|+|Y_0|+K_a b r\le B_j.                         \tag{5}
$$
At least $b-j+1$ groups each receive $r$ certificates, physically disjoint outside $W$ across the entire allocation. Each certificate occurs on an actual intrinsic near-maximum at its step, with its chosen tips present. The enclosing near-maxima can differ.

Start all counters at zero. While at least $j$ groups are unfinished, take the survivor guaranteed above, choose any unfinished completely blocked group, assign its certificate and add its whole support to $Y$. Before each step fewer than $br$ certificates have been used, so the strict budget holds. If one cannot produce such a survivor the current deletion already pays. This argument also allows the initial partition to be replaced by any list of candidate groups provided one can request $j$ pairwise record-disjoint unfinished groups at each step.

There is a stronger conclusion **inside one selection** for the witness points alone. Take any such survivor $T$ and greedily assign complete witnesses on pairwise disjoint subsets of $T$ to distinct groups. After $h$ assignments, remove their at most $8ah$ witness points from $T$ in the comparison. If no further assignment is possible, every remaining group has an insertible point there. Hence $b-h\le j-1+8ah$, or
$$
                          h\ge (b-j+1)/(8a+1).                       \tag{6}
$$
The supporting tips in $H-Y$ may coincide between groups in (6). It would be invalid to assert both forms of disjointness for a single survivor by combining the two extractions.

### Scale in the actual graph

Take $t$ records from one independent pool in [HubRecords §3](HubRecords.md#3-application-to-both-alternatives-at-ramsey-order). In either alternative there is such a pool of order at least a constant times $C/\log^2 C$. Use the single-pool estimate there, giving $t=\Omega(C/\log^5 C)$. The record vertices are pairwise anticomplete between records, since their owners are independent. Restore all other vertices.

For any prescribed partition with bounded $a$, $b=\Theta(t)$. Take $j=\lfloor b/2\rfloor$. Since $B_j>M(j)=\Omega(b^2/\log b)$ by disjoint union and [Ramsey growth](RankLoss.md), (5) permits $r=\Omega_a(b/\log b)$ even after a preliminary veto of at most $B_j/4$ points. This gives $\Omega_a(b^2/\log b)$ disjoint exterior certificates, each simultaneously blocking every possible returning vertex of its assigned group. The initial construction charges no neighbourhoods to this second comparison. In a region with no original bare blockers each of the certificates contains the exterior part of an induced diamond at every record vertex.

## 4. A separation at the same opening price

Take $t$ disjoint diamonds with spines $a_i b_i$ and tips $x_i,z_i$. Add four independent exterior classes $A,B,F,J$ of sizes $L+t,L,L+2t,L$ respectively, with $L>\max(4t,M(t))$. Join $A$ completely to $B$, and $F$ completely to $J$. At every diamond join $A$ to both tips, $B$ to $a_i$ and $F$ to $b_i$, with no other edges. All edges outside the diamonds or joining them to the exterior are bare. The only triangles are the two per diamond.

Open just the $4t$ record vertices. Every safe exterior set misses $A$ or $B$. If it misses $A$, both tips per diamond are available. If it meets $A$, it misses $B$, and $a_i$ is available in every diamond. Thus $t$ returns are guaranteed without clearing any neighbourhood. A selection containing $A$ and $F$ in full allows just the $a_i$'s. In particular $\mathcal F_{2t}$ is empty.

The actual cap falls by exactly $t$. The exterior rank is $2L+3t$. A maximum of the original graph must use one whole class on each of the two exterior joins, since $L>4t$ and all members of a class have the same neighbours. With choices $AF,AJ,BF,BJ$ the possible record contributions are respectively $t,2t,2t,3t$. Adding their exterior orders gives maximum $2L+4t$.

By contrast every vertex has at least $L$ originally bare neighbours. Any fixed nonempty return, even with an entirely different opening, must pay for all the bare neighbours of any point returned, since an unpaid singleton would block it. Thus no fixed nonempty return works at cost $4t$. The adaptive cost is at most $M(t)$ **when $t$ is sufficiently large** by Ramsey growth, while every fixed cost exceeds $M(t)$. The host is far below first-failure order. This compares return costs, not the actual Ramsey order of the host.

The outstanding case is the physical supply in (5) coexisting with the common-survivor requirement (6). Neither separate evidence nor the count of cheap records forces a transversal violating (3). [Finite checks](record_transversals.py) compare (2) with direct rank maximization under every exterior deletion of a supported example and check the family formula.
