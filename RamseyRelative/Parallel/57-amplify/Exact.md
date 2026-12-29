# Exact price with the original nonadjacent pair retained

**Theorem.** For every integer $h\ge1$ there is a finite K₄-free noncolourable host with exactly three actual deletions and price **exactly $h+1$**. Every adaptive execution deletes the same three independent roots, with the full minimal ten-clause links, and stops. On both sides of every good terminal signing the same nonadjacent pair works unedited. The same $h+1$ bare erasures give a third site **keeping both rows and their nonedge**, with all three sites independent. The lower bound permits arbitrary reselection of rows, sign and site graph, including mixtures of insertions and erasures in the final old graph.

The proof changes family II of the [original report](README.md). Read [Centres](Centres.md) for the geometric existence argument. The idea is to leave just one support through zero at deficit two. The proof first rules out contacts with that support except possibly in the class of one singleton $v$. A contact there would cost one distinct edit for each of $h+1$ groups. The upper witness attains all those costs at one old point.

## 1. Indices, offsets and host

Fix $g=h+1$, take $t$ a sufficiently large power of two, and put $n=3t+1$, $r=\sum_{j=0}^t\binom nj$. Use [Geometry §§1–2](Geometry.md) with this $t$, including its partition of the high indices. The maximum weight $2r$ supports are precisely the radius-$t$ balls, replacing zero by both split points $a,b$ when present. As before $S$ consists of the cube labels of cardinality at least $2t+1$, $H$ is its boundary at $2t+1$ and $S^+=S\setminus H$. A ball avoiding zero belongs to $\mathcal A$ and a ball through zero to $\mathcal B$. Designate $p,v=\{p\},T_0,s_1,\ldots,s_g$ and the ordinary and critical centres as in Centres §1. Use
$$
 T=S^+\cup T_0.
$$
Every $\mathcal A$ support meets $T$. Each designated ball meets $T$ in a single boundary index and omits $v$ since its centre has size $t+1$ off $p$.

**A support adjustment.** On the unsplit cube put $D_{zx}=\mathbf1_{x\in B(z)}$. This integer matrix is invertible over the rationals. Indeed an off-diagonal entry of $D^2$ counts an intersection paired without fixed points by translation by the difference of its centres. A diagonal entry is $r$, odd since modulo two
$$
 r\equiv\binom{3t}{t}\equiv1.
$$
The first equality follows from Pascal cancellation. For the second, $(1+X)^{3t}=(1+X^t)^3$ over the field of two elements. Thus $D^2$ is the identity modulo two.

Solve over the rationals and multiply by twice a common denominator to obtain even integer offsets $c_x$ and an even $L\ge2$ satisfying
$$
 \sum_{x\in B(z)} c_x=-L\,\mathbf1_{1\le |z|\le t}.
$$
All are fixed before choosing $m$. Put the offset $c_0$ of the empty cube label on the split class $a$. Write $C=2rm$. The resulting nominal totals on supports are $C$ on $\mathcal A$, $C-2$ on the split version of $B(0)$ and $C-2-L$ on every other $\mathcal B$ support, including the allowance for markers.

**Construction.** Take [Core](Core.md) and the contacts of [README §2](README.md#2-inputs-and-class-sizes) in family II. We specify all changes. Use $k$ odd, a core layer $Y_i$ at each $i\in T$ and the independent set $W$ of $w=h|Q|$ markers. For sufficiently large $m$ use the following sizes.

* $|U_a|=m-w-2+c_0$, $|U_b|=m$.
* At nonzero $j\notin H$, $|U_j|=2m+c_j-k\mathbf1_{j\in S^+}$.
* At $i\in H$, $|U_i|=\mathbf1_{i\in T_0}$ and the number of five-cycles is $l_i=(2m+c_i-|U_i|-k\mathbf1_{i\in T_0})/2$. These are integers by parity. As before $V_i$ denotes the full private part including any cycles.

Call the nonboundary classes large. Choose $u\in U_v$ and one representative $b_j\in U_j$ at each high label $j\in S^+$. **Omit the edges $u b_j$ from the host**. They would all be present in the complete joins since $|j|\ge 2t+2$. These omissions are part of the starting construction. The edges from $u$ to the singleton points $d_i\in U_{s_i}$ are present, because $p\notin s_i$. All other boundary singleton labels contain $p$, so their points are nonadjacent to $u$.

All new host edges are bare as in README §2, and omitting bare edges neither creates nor removes a triangle. No core vertex is involved in these omissions or in the later erasures. [Core §§1,3](Core.md) therefore applies without change. The exact ten-clause formulas and noncolourability persist. Every surviving root is live inside itself and the nonroots, all live points are in the core, and the surplus bare contacts strictly favour roots in both $2M'+4B'$ and $3M'+2B'$. The failed trials with three and two roots cost no deletion. All ties in the adaptive choices give two nonterminal root deletions and the last first trial succeeds. Marking is frozen throughout.

## 2. The pair, third row and cycle choices

Use the original nonadjacent pair. Each of its rows contains every boundary singleton, one point per high class (distinct between rows and different from $b_j$), and one independent pair per cycle, disjoint from the other row's pair there. The proposed third row contains
$$
 \{u\}\ \cup\ \{b_j:j\in S^+\}\ \cup\
 \bigcup_{i\in T_0}U_i
$$
and one independent pair per cycle. The $g$ paid changes are precisely the erasures $u d_i$ for $1\le i\le g$. Use no site edges. The only possible remaining row conflicts are between $u$ and prescribed cycle points in the third row.

Use conditions 1–3 of [Independent §1](Independent.md#1-prescriptions), with $h+2$ in place of $h$ for cover multiplicities. Require the disjointness count there against all three rows, and also between every two rows, at least $m/10$ cycles per boundary index. Require the third pair to be disjoint from the prescription of $u$ on **every** cycle where $u$ prescribes. These conditions are simultaneous. Sample the old prescriptions as before. On each cycle sample the first two row pairs as a uniform ordered disjoint pair of pairs, independently of the old prescriptions. Sample the third uniformly among pairs disjoint from the prescription of $u$ if present and uniformly among all five otherwise, independently of the first two. Each row pair is uniform by symmetry. The only dependent comparisons needed within a cycle are the required disjoint ones, where the event is certain. All other comparisons in the count are between independent uniform pairs. Choices are independent across cycles. The same binomial and subset bounds therefore apply, since $l_i=m+O(1)$ and each large class has size $m+O(1)$ or $2m+O(1)$.

## 3. All upper ranks and exact cap

Check the original host and the graph after the $g$ erasures together. We detail the changes to [Independent §§2–4](Independent.md). Consider any selection of at least $C-3$ old points obeying the remaining bare constraints and core safety. Allow the roots for the host check. Let $P=|V(J)|$, $\eta=1/(10000P)$ and $R$ be the indices of large classes contributing at least $\eta m$ points. These indices are independent, since exceptions in class joins only involve the individual point $u$ and at most one point in each opposite class. Form
$$
 B=R\cup\{i\in H:N_J(i)\cap R=\varnothing\}.
$$
This is independent. Boundary indices off $B$ contribute at most $2P\eta m$ cycle points by the subset condition, and large classes off $R$ at most $P\eta m$ points. Thus the upper bound is $m\lambda(B)+3P\eta m+O(1)$, including all fixed offsets and all noncycle points off the large classes. Necessarily $B$ has weight $2r$. Each represented large class has at most $3P\eta m+O(1)<m/4$ omissions. Every off-support cycle is now excluded by its vertex multiplicities.

A selected large-class point off $R$ is a stray. Its index has a neighbour on $B$ by maximality and none in $R$ since a representative cannot coexist with a large neighbouring class. In particular **$u$ cannot be a stray**. By Geometry §4 every support omitting $v$ contains a nonboundary neighbour of $v$. Even if that neighbour is high, all but one point of its represented class exclude $u$. In particular, on a ball of centre size $t+1$ omitting $v$, an extension of that centre to size $2t$ off $p$ already gives such a neighbour.

Each stray prescribes at some represented boundary index. No two can share one there, since they would lose $m/10$ cycle points, contradicting the coarse bound. Thus at most $P$ strays occur and the nominal estimate improves large-class omissions to $O(1)$. Every $i\in S$ off $B$ has a neighbour in $R$, excluding all its $Y_i$ by positive cover frequency, and excluding any singleton since at most one point of the represented class could fail to see it. In particular no paid or initially omitted pair can have both endpoints in such a selection. When $u$ occurs, $v\in R$ and all its exceptional neighbours are off the support and excluded.

For $B\in\mathcal B$ there are no strays. Matching the core to its markers gives the nominal bound of §1 less the actual large-class omissions. For $B\in\mathcal A$ count any selected markers as outsiders together with strays. A represented high class excludes all markers, so a selected marker sees all the represented boundary singletons on a ball with centre size $t+1$. Each stray sees one too. For a split index use the two-part condition in Geometry §2 to exclude centres of size at least $t+2$. For a nonzero stray $j$, $B\cap B(\bar j)$ is nonempty and lies entirely in $H$, so by the intersection fact it contains every boundary extension of some $(t+1)$-set. In each case $T_0$ supplies a singleton, and $u$ was ruled out as a stray. The disjoint-pair loss again excludes two outsiders prescribing at the same represented boundary index. Hence the selected outsiders cost distinct omitted singletons. Summing the core-layer and cycle bounds, counting the core at least once, yields at most $C$ less the actual large-class omissions. All classes and private covers on any $\mathcal A$ support give a host-independent $C$-set. This proves exact cap.

Now include sites. Selections with fewer than $C-3$ old points are harmless. On $\mathcal B$ the two units pay for the pair, and whenever all three occur the third forces omission of $u$ on $B(0)$, with at least $2+L$ slack elsewhere. On $\mathcal A$ any selected site excludes every outsider by the $m/10$ loss against its cycle pairs. If a high class occurs, each selected site forces a distinct omission there. Otherwise some boundary singleton is represented, so one site costs at least one omission. Two or three sites additionally lose at least $m/10$ points on that index's cycles by their disjoint-pair count, more than sufficient. The three rows are independent after the specified erasures and the original two are independent before them. This proves all ranks, including the empty part, both for the unedited nonadjacent pair and for the triple preserving it.

## 4. Lower bound against arbitrary reselection

Fix either side of any terminal signing. On the old labels take **one** final triangle-free $K$ of cap at most $C$, differing in at most $h$ pairs from that side of the host in §1. An edit is a toggle relative to this actual side. Every new site requires an independent row in $K$ hitting every independent $C$-set there. Call such a row a candidate.

The nonedge protections of [README §4](README.md#4-what-arbitrary-edits-can-do) still hold. To spell out the accounting, an insertion with $h$ old common neighbours would also need $h$ distinct erasures. Compatible class points use common large neighbours or simultaneous cycle neighbours at a common boundary index. Class points with a private point on the same support, and points of distinct private parts, use joint prescriptions from a common nonzero class outside $S$. These witnesses exist by Geometry §2. In using one common class for these protections at most one point there is lost by the initial omissions. A common class at $v$ can lose $u$, and a common high class can lose its chosen $b_j$. No cycle prescriptions were lost. The extra cover multiplicities in §2 suffice. Markers with one another or with a class on $\mathcal B$ have common cycle neighbours at a shared boundary index. Points in $S$ classes with a core nonroot use its $h$ markers, and absent rims use their $h$ opposite centres.

As in the main report let $D_1$ record toggles inside a private part $V_i$ or between it and $M$, and $Z$ record insertions between a class and $M$, by index. Thus $|D_1|+|Z|\le h$, and $Z$ avoids $S$. In lists of nonempty cube labels always discard split indices. We can ignore $v$ too when choosing designated balls. No present rim can be erased. Take an ordinary ball avoiding $D_1,Z$ by Centres §1 and use all its classes, the sole core layer's $k+1$ link witness and independent pairs on its cycles and all other represented cycles. One of the $h$ opposite centres has neither leg inserted, since the rim erasure leaves at most $h-1$ insertions. Protection and avoidance yield an independent $(C+1)$-set. Thus intact responses in Core §2 are available despite arbitrary other core changes.

**Projection with free initial omissions.** Let $R$ now denote the indices touched by a candidate in the classes. Form $X$ by adding each $i\in S\setminus R$ for which every $j\in R\cap N_J(i)$ suffered some erasure from $U_j$ to $V_i$. Empty lists qualify. All index edges of $J[X]$ **except** those between $v$ and $S^+$ cost distinct paid erasures. Inside $R$ use row independence, and for added indices use the defining erasure. No charge here is of type $D_1$ or $Z$. The exception is deliberately allowed even when an actual paid erasure could have been used.

Every $\mathcal A$ support meets $X$. Otherwise take all its classes and, for each represented $i\in S$, a prescribed cover in $V_i$ from a row point of a neighbouring class whose incidences there suffered no erasures. Such a class exists by nonaddition of $i$. The cover remains independent and disjoint from the row because it is still in that point's neighbourhood. The protections join these choices into a missed top. Its size is exactly $C$ since all $\mathcal A$ offsets sum to zero.

Put $O=X\setminus(S\cup\{a,b,v\})$. Each $x\in O$ has $B(\bar x)$ as its neighbourhood, a member of $\mathcal A$. Hence it has an incident paid index edge in $X$, giving $|O|\le2h$. Neither split point belongs to $X$. If one did, $|X\cap H|\le h$ since all its boundary edges cost paid erasures. An ordinary ball avoiding $O\cup(X\cap H)$ misses $X$, since it omits $v$ and contains neither high nor split indices.

**Forcing a singleton.** Any designated ball avoiding $O,D_1,Z$ forces the row to use its one boundary singleton. Indeed without it the ball misses $R$. Use all its classes, the disjoint response in its sole intact core layer, and pairs avoiding the row on each of its intact cycles. The only two core points ever needed together are endpoints of an absent rim. All joins follow from the protections, the intact parts and avoidance of $Z$. This would be a missed $C$-set. The argument works for either ordinary or critical balls.

All outsiders in $O$ are actual class contacts since enlargement added only indices in $S$. For each ordinary avoidance request we can also forbid $h$ further nonempty cube labels, since the total is at most $4h$. Thus the candidate has more than $h$ distinct boundary contacts, excluding $W$. Any two candidates share a singleton by one ordinary ball avoiding both outsider lists and the common damage, at most $5h$ labels. Moreover **no $x\in O$ has size at most $1.01t$**. Otherwise request an ordinary ball whose singleton label $F$ is adjacent to this $x$, also forbidding the labels of all boundary classes with an erasure from $U_x$, at most $h$ labels. The forced contact would still see the row point in $U_x$, impossible.

## 5. The exact charge

Suppose the candidate touches $U_v$. Account for the $g$ groups as follows, using the targeting relation in Centres §2.

1. Each group targeted by a label in $D_1$ or $Z$ (ignoring split indices and $v$) can be charged one of the corresponding damage edits. A label targets at most one group, and an edit here records just one label.
2. For each as yet uncharged group targeted by a label $x\in O$, use an incident paid projection edge of $x$. These charges are distinct. Two different targeting outsiders have size greater than $1.01t$ and hence are nonadjacent by Centres §2, so they cannot use the same index edge. These are class or class-to-private erasures, separate from step 1.
3. For each remaining $i$ take a critical ball of group $i$ avoiding $O,D_1,Z$ off the split points and $v$. No listed label targets $i$. Its singleton $d_i$ is forced. Since $U_v$ originally sees all of $U_{s_i}$, row independence requires a paid erasure between them. Distinct $i$ give different pairs. None is an edge charged in step 2 because neither endpoint index is in $O$.

This requires $g=h+1$ edits, a contradiction. Thus **every candidate misses $U_v$**.

All candidates now miss the classes of the split $B(0)$, whose nonzero labels have sizes at most $t$. They miss $W$ too. Those entire classes together with $W$ are protected and have size $C-2$. Any two candidates intersect by §4, so no two new sites can be adjacent in a triangle-free extension. Three sites with this one independent $(C-2)$-set exceed the cap. This excludes every triple through budget $h$ on either side, with no restriction on intermediate graphs, repetitions or changes to the original pair.

Together with §3 this proves the theorem. The through-zero deficit and the $g$ different charges occur in one host with one core, regardless of $h$.

## 6. Interpretation and a shorter existence argument

For the weaker question without requiring the optimal repair to keep the pair, there is a continuity proof on the original family II. Fix a signing. Pre-erase its finite upper star one edge at a time. Every prefix preserves the old safe cap by the full-star bound and the original attainment. The independent pair survives, the graph of marks and all scores at live vertices stay unchanged, and all three deletions persist. Distance to the set of successful old graphs on a fixed side is 1-Lipschitz in the old-pair metric, and so is the minimum over the two sides. Its integer value runs from at least $h+1$ to zero, so some prefix gives equality. Taking a further minimum over signings gives one prefix with the lower bound on all signings and equality on some signing. That reasoning alone does not identify a common optimal repair preserving the pair. Sections 1–5 give precisely this stronger conclusion.

**For synthesis.** Use the theorem here for exact prices, including the independent pair requirement. Use [Centres](Centres.md) for the two avoidance claims and [Core](Core.md) for private responses and the paid trace. This is a paper proof with finite probabilistic existence arguments and two elementary integer comparisons. It does not rely on any unverified solver output. No host was enumerated or theorem kernel-checked here. The upper repair restores the full order on these examples. The unrestricted comparison for arbitrary hosts remains open.
