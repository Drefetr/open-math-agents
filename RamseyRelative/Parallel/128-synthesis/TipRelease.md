# Moving exterior tips into the return pool

**Result.** All releases from one safe exterior can be priced on a single family of obstructions. A released point always contributes one to the maximum certifiable order, even when it adds internal triangles. The remaining bill is the Ramsey jump minus the number released. For the full pool, retaining just one vertex forces a robust obstruction on its link whenever its bare degree is below the last jump. Release is not a universal cure for the local octahedral obstruction.

Use the [inductive return criterion](InductiveReturns.md) in one $K_4$-free graph $G$. Write $R$ for an original safe set of size $C-d>0$, $W$ for a disjoint pool, and $U=R\cup W$. We may take $U=V(G)$. Keep all witnesses frozen in $G$. A physical deletion used to obtain $R$ does not erase its vertices from the original comparison.

## 1. Exact release ledger

For $Y\subsetneq R$ put $A=R-Y$, $y=|Y|$. The new candidates are
$$
 V_Y=Y\ \sqcup\ \{w\in W:A+w\text{ is safe in }G\}.
$$
In particular the old candidates persist. For each $w$ in $W$ list the sets $f-\{w\}$ for original forbidden sets $f\subseteq R+w$ containing $w$. These are singles or pairs. The point is available exactly when $Y$ hits its entire list. Let $g_Y$ be the number of newly available points of $W$ relative to $Y=\varnothing$.

A pair in $V_Y$ is mandatory if originally bare or supported by **some** member of $A$. Losing one tip need not release a pair. Conversely a revived point can acquire a mandatory pair with a released point. All original triangles in $V_Y$ matter, including those containing one or two released points.

Let $\kappa_Y$ be the minimum number of candidates to omit so the remaining pool admits the signing of [Inductive returns, section 2](InductiveReturns.md#2-exact-signing-and-a-structural-obstruction). Define
$$
 s_Y=|V_Y|-\kappa_Y,\qquad
 h_Y=|U|-|A|-s_Y=|W|-|V_\varnothing|-g_Y+\kappa_Y .
$$
These are certificate sizes and losses, not conditional safe ranks. In a first failure smaller-cap comparison forces
$$
                         s_Y\le M(d+y).                            \tag{1}
$$
Otherwise the certificate supplies $d+y+1$ points alongside $A$. With $\sigma=M(d)-s_\varnothing$, the exact condition to beat (1) is
$$
 \boxed{g_Y+\kappa_\varnothing-\kappa_Y>
     M(d+y)-M(d)-y+\sigma.}                                        \tag{2}
$$
Equality only attains the permitted order. The left side is the saving $h_\varnothing-h_Y$. In fact $h_Y$ never increases under further release. This does **not** assert monotonicity of $\kappa_Y$ on the enlarging candidate set.

## 2. One certificate space for every release

Fix $X\subseteq U-A$ of points we are willing to leave unused. On $U-X$ seek a spanning subgraph retaining every **original** bare edge, and retaining every original triangle or covering it by a bare edge. Require all of $A$ to be isolated. Equivalently every intrinsically safe selection in the subgraph must be originally safe, and the vertices in $A$ must be isolated.

**Isolation lemma.** Such a subgraph exists exactly when every point outside $A$ in $U-X$ is available against $A$ and these points admit the mandatory-pair certificate.

Indeed no original bare edge can touch an isolate and no triangle can use two isolates. Every triangle through exactly one isolate must be covered by the opposite bare pair. Conversely extend the return certificate by isolated vertices $A$. Availability and the pins check all original conflicts touching $A$.

Thus $h_Y$ is the minimum $|X|$ in this one problem. If $Y$ grows, simply stop requiring some vertices to be isolated. They can remain isolated and now count toward the return order. In particular
$$
 s_{Y'}\ge s_Y+|Y'-Y|\qquad (Y\subseteq Y'\subseteq R).
$$
The combinatorial statement includes $Y'=R$, but the smaller-cap inference (1) does not. At that endpoint the unchanged induced graph suffices.

### A simultaneous cover formulation

Precompute the following records $(D,B)$ on $U$, where $D\subseteq R$ are required isolates and $B$ is the full vertex support including $D$.

* For an original bare edge, take either one endpoint in $R$ as $D$ and the edge as $B$.
* For an original triangle, take any two vertices in $R$ as $D$ and the triangle as $B$.
* Take a failing triangle signing system on any subset of $U$. For each prescribed negative triangle edge choose an actual tip in $R$ outside the system's vertex set. Let $D$ be the set of chosen tips and $B$ the system vertices together with $D$. Use all choices of pins and sources. One may restrict to minimal failing systems. By the [strict incidence condition](InductiveReturns.md#2-exact-signing-and-a-structural-obstruction), each nonempty set of unpinned edges in a minimal system meets more rows than its size.

A release and omission choice works exactly when
$$
          Y\cap D\ne\varnothing\quad\text{or}\quad X\cap B\ne\varnothing
                    \quad\text{for every record}.                 \tag{3}
$$
Necessity follows by retaining just the isolation requirements $D$ and restricting the certificate to $B$. Such restriction preserves the original conflict condition, even if more edges become bare. This also handles records whose system vertices include other retained isolates. For sufficiency a failed availability check supplies a first or second record. Otherwise a residual signing failure on $U-(X\cup A)$ supplies a third record by choosing tips in $A$. No system is imported from a different graph.

For fixed $X\subseteq U$ let $y_X$ be the smallest size of a subset of $R$ containing $X\cap R$ and hitting all $D$ with $B\cap X=\varnothing$. This is one transversal problem. For this $X$ it suffices to test $y_X$ because $M(d+y)-y$ is increasing by disjoint union with an edge. If $y_X<|R|$, the descent test is
$$
                |W|+y_X-|X|>M(d+y_X).                             \tag{4}
$$
This prices only one copy of a tip shared by many demands. A release need not avoid $X$, but a released point in $X$ is not credited with a return.

## 3. Full-pool consequences

For $U=V(G)$ of order $M(C)+1$, let $a=|A|>0$. With $\Delta_a(C)=M(C)-M(C-a)$, (1) says
$$
                       h_Y\ge\Delta_a(C)+1-a.                     \tag{5}
$$
Equivalently isolating $a$ retained points while omitting at most $\Delta_a(C)-a$ other points suffices. For any fixed $X$, test the **largest** isolation count $|R|-y_X$ by (4). No simultaneous choice of smaller-cap extremizers is used.

### The last retained vertex

Keep just $r\in R$. Write $B_r$ for its original bare neighbours, $b_r=|B_r|$, and $P_r=N(r)-B_r$. Exactly $B_r$ is blocked. The remaining pins on triangle edges are supplied by $r$ alone. Put $L_r=G[P_r]$ and $k=\Delta_1(C)-b_r$. If $k>0$, after **every** further omission of fewer than $k$ available vertices, the following restrictions hold.

1. The remaining graph cannot be partitioned into two triangle-free shores. Such a split would certify all remaining points by [the single-tip rule](InductiveReturns.md#3-two-safe-shores-force-two-different-exterior-tips).
2. It contains a minimal signing obstruction pinned by $r$. Its own vertex set cannot be partitioned into two triangle-free shores either. This follows by applying the single-tip rule to its induced graph.
3. Some link edge still has a second tip among remaining vertices. Otherwise all mandatory edges are already bare there and the induced graph works.

In particular
$$
 \tau(L_r)\ge k,\qquad
 \deg(r)\ge\Delta_1(C)+\alpha(L_r).                               \tag{6}
$$
Deleting a link cover leaves no pin on a triangle. The degree inequality follows from $|P_r|=\tau(L_r)+\alpha(L_r)$ and also holds if $k\le0$. More precisely one may cover the triples formed by the ends of a link edge and any second tip outside $B_r\cup\{r\}$. That cover must cost at least $k$, so a maximal disjoint packing has size at least $\lceil k/3\rceil$ for positive $k$.

This distinguishes two obstacles to releasing all but one point. A sufficiently large bare degree already consumes the order margin. Otherwise a single retained tip must sustain a deletion-resistant family of triangle systems that admit no two-shore partition. The latter conclusion concerns the whole available graph, not a promise that an original two-shore pool stays two-shore when released vertices enter it.

## 4. Check all new triangles together

For a proposed omission set, split the remaining candidates into old-pool points and released points. Fix labels $-,0,+$ on edges internal to each part, meeting internal triangle rules and all pins there. Include edges that occur only in mixed triangles. The existence of an extension over all crossing edges is exactly a 2-SAT question.

For each crossing edge $e$ use indicators $p_e,n_e$ for a positive or negative sign, with at most one true. Both false means zero. Require $n_e$ on mandatory crossing edges. Every mixed triangle has a single internal edge and two crossing edges $e,f$.

* Internal positive requires $n_e\lor n_f$.
* Internal negative requires $p_e\lor p_f$.
* Internal zero requires $p_e\leftrightarrow n_f$ and $n_e\leftrightarrow p_f$.

These are exactly the all-zero or both-signs alternatives. They include triangles through two released points, even when both crossing edges have pins. The internal choices can vary. This does not turn their optimization into one 2-SAT run.

## 5. What release can and cannot buy

**The increment can be paid in a graph satisfying the comparison.** Take a triangle-free extremizer at rank $D$, add a nonempty independent set $A$ as isolated vertices and put $C=D+|A|$. Take $Y$ of size $1\le y\le D$ in a maximum independent set of the extremizer. Use $R=A\cup Y$ and the full remaining pool. Initially $d=D-y$. The original available points have order at most $M(d)$ since they can all be tested alongside $Y$ for independence. After releasing $Y$ the entire extremizer is certified and $s_Y=M(D)$. Thus $s_Y-s_\varnothing\ge M(D)-M(d)$, including any old slack, but there is no strict excess. This example uses only one extremizer.

**Releasing every possible proper subset can still fail on the same local test.** Use the [octahedral family](InductiveReturns.md#realization-with-an-actual-witness-and-arbitrary-support-multiplicity) with any multiplicity $k\ge1$, its actual exterior $R$ of deficit two and its twelve-point pool $W$. The six octahedral points are available, but their mandatory cycle prevents a certificate on all six. Five can be certified. For instance remove corner 0, keep the surviving cycle edges and edge 24, and erase the other edges. Each remaining triangle has a retained bare side. Thus $s_\varnothing=5=M(2)$.

For every release $Y$, each revived leaf $l_i$ requires its distinct bare neighbour $z_i$ to lie in $Y$. Hence $g_Y\le y$, even allowing releases of the old module points, the path points and all copies of any pins. For $y\ge1$,
$$
               s_Y\le |V_Y|\le6+2y\le M(2+y).
$$
Indeed $M(3)=8$, and the [four-point step](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs) pays at least four more per rank thereafter. At $y=1$ even equality is impossible. Reaching eight candidates would require releasing a $z_i$, leaving the entire pinned octahedron unchanged. Its obstruction survives by restriction. Thus **no nonempty proper release even matches the jump** on this pool, granting full credit for newly available points and for moving $Y$ itself.

This is not a first failure. The separate deletion of $P\cup H$ in the earlier construction pays. The conclusion about all releases concerns the specified pool, not every enlargement of it. In a first failure the full-pool tests (3) through (6) must also hold.

## 6. Scope and verification

The normalized release cost is monotone, but a fall fast enough to beat the Ramsey bill has not been forced. At a full-pool singleton anchor with positive margin, a residual one-tip obstruction must survive every affordable omission. It is unknown here whether all anchors can meet this requirement together with the intermediate release prices.

Run [tip_release.py](tip_release.py) with assertions enabled. It compares direct isolation subgraphs, the conditional signing test and the simultaneous records on 182,517 choices of retained safe set and kept pool across all 958 labelled five-point $K_4$-free graphs. It checks single-point monotonicity, the mixed triangle truth table and all six single-corner omissions of the octahedron. The arbitrary-size arguments remain paper proofs.
