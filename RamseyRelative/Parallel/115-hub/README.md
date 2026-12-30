# 115 · Paying for two copies of a hub contact

A supported odd cycle can force marked rows at **both 0 and 3**. One copy is paid by the deleted hub spokes. The second can use other deleted marks. On the family below the minimum cost of the two copies is exact, even allowing unequal extra rows. The first tie is at 308 added vertices.

## Paper theorem

Use [Bare §1–2](../../JointRepair/Bare.md) and [Guard §1](../../JointRepair/Guard.md). In a finite simple $K_4$-free host $G$, a mark is an edge in a triangle, $\mu$ counts unordered marks, and safe sets contain neither triangles nor bare edges. Use the six safe cycle roots $x,u,y,v,w,l$ around $a$, the mixed minimum rows of losses $10,9,9$ at $ux,yv,wl$, and the five-tip case. Thus $D$ outside the latter two rows omits fifteen labels including the roots and hub. With $T_{rs}=N(r)\cap N(s)$ put
$$
H=D\cap T_{vw},\quad T=D\cap T_{ux},\quad J=H\cap T,\quad
Q=T-J,\quad R=D-(T\cup\{p\}),\quad Z=N(a)\cap D.
$$
Here $p\in H$, $up$ is bare, $|T|=4$, and $|R|=n-20$. Start with $J$ empty and $A=R\cap T_{uy}, B=R\cap T_{xl}$. For nonempty $J$ use Bare §2's enlargements with support in $G[D]$, subject to the checks below.

Keep $G[D]$ unchanged. Install the [Twenty §1](../../JointRepair/Twenty.md) graph $F$ on fifteen sites. Start with core rows $C_i$ given by $A$ at 6,7, $B$ at 2,4,5, $H$ at 8 through 11 and $Q$ at 12 through 14, empty elsewhere. Use disjoint independent classes. Choose additions $L_i\subseteq Z$ and join site $i$ to $U_i=C_i\cup L_i$. Denote the result by $O$. Require

* $Z$ disjoint from the classes, adjacent sites having disjoint rows, and $L_i$ anticomplete to $C_i$ for every $i$.
* For each independent site set $I$ use the return $P_I$ below. Put $B_I=\bigcup_{i\in I}\{z\in U_i:N_G(z)\cap U_i=\varnothing\}$. Check that $P_I$ is safe in $G$, and that $B_I$ contains every bare contact in $D$ of its members and every tip in $D$ of its internal edges.
* For each $r\in P_I$, each edge $zt$ in $G[D\cap N(r)]$ **marked in $O$** must meet $B_I$ or have both ends together in some $U_i$ with $i\in I$. Compute support by a witness in $D$ or joint membership in **any** output row, even unselected.
* With $k_i$ the number of nonisolated vertices in $G[L_i]$, require
$$
\sum_i k_i < \mu(G)-\mu(G[D])-b,
$$
where $b$ counts distinct edges bare in $G[D]$ lying in at least one $G[L_i]$.

Then $O$ has order $n$, is $K_4$-free and satisfies $S(O)\le S(G)$ and $\mu(O)<\mu(G)$. Thus at a least failing cap $C$ with $n=M(C)+1$, $M(C)=R(3,C+1)-1$ for positive $C$, $M(0)=0$, this input is impossible under global minimum marks at that order and cap. No smaller-cap mark comparison is used.

### Return and proof

A class is used if its group meets $I$. Begin with $y,l,v$.

1. If $H$ is used add $w$. If also $Q$ is used add $u$ for use of $A$ and $x$ for use of $B$.
2. Without $H$, add $x$ if both $Q,B$ are used. Otherwise keep the three for $|I|\le3$. For larger $I$ replace them by $a,x,y,w$.

These returns have size at least $|I|$. The last case occurs exactly for
$$
036(12),\quad 067(14),\quad 06(12)(14),\quad 136(12)
$$
with parentheses denoting one two-digit site. A finite certificate is `verify` in [hub.py](hub.py), looping through every 15-bit subset, rejecting those containing an edge and checking the sizes and this exact list. The graph and groups are imported from `bare.GUARD`. This also checks triangle freedom of $F$.

Every triangle is internal to $D$ or consists of one site and an edge in its added row. Indeed two adjacent sites have no common old contact, and core contacts are isolated within their rows. In particular site edges and all core spokes stay bare. Each added row is triangle-free as a subset of the hub link, so no four-clique arises. The marks on $D$ are exactly the intrinsic marks plus the $b$ promotions, all ambient marks since $a$ witnessed every promoted edge. Each site accounts for exactly $k_i$ marked spokes, even when rows coincide. This proves the count. Equivalently reserve the surviving old marks, order all remaining input marks, and match successive marked spokes to successive remaining marks. The strict inequality leaves at least one unused.

A safe selection has independent sites $I$ and an ambient-safe old part $E$, possibly unsafe intrinsically in $D$. It misses $B_I$. The bare and tip tests exclude forbidden pairs across the return and triangles with two returning labels. For a triangle with one returning label the old edge must be marked in $O$, hence is blocked by a missed endpoint or would already form a selected triangle with a site. This proves safety of $E\cup P_I$ and the cap bound. Conversely, given the row conditions, each failed restoration test witnesses failure of that particular return with $I$ and zero, one or two old vertices. This is the local blocking argument of [111 §§3–4](../111-synthesis/Returns.md) with a separate test per selection.

### A direct two-copy rule

For a simpler sufficient test take disjoint independent $S_6,S_0,S_{12}\subseteq Z$ as in Guard, with $S_6$ missing $N(A)$ and $S_{12}$ missing $N(Q)$. Their union $S$ must contain the bare hub contacts and the contacts shared with $x,y,w$. Put them respectively at 6, at both 0 and 3, and at both 12 and 14. Add $P\subseteq Z-S$ to **both 0 and 3**, requiring only anticompleteness to $S_0$ there. In particular $P$ may see $A,S_6,Q$. Require every edge on $Z-S$ supported in $D$ to lie inside $P$ (take all their endpoints, for example). The only further supported edges there after the edit are inside $P$ too. Every exceptional set uses 6, meets 0 or 3, and meets 12 or 14. Thus all of $S$ is bare-blocked and every residual marked pair is jointly blocked. Moving just one endpoint onto a marked spoke would not give this implication.

For clarity, sufficient root hypotheses for this shortcut are the ordinary Guard coverage tests with guards empty at $y,l,v$, $H$ at $w$, $A\cup H\cup Q$ at $u$, $B\cup Q$ at $x$, testing link support in $O$. Each ordinary return uses all groups needed for its guards. Require the safe quartet $a,x,y,w$ and the same bare, tip and link tests for its three nonhub roots with common guard $Q$ (tips here concern edges among those three). These checks and the forced hub contacts give all the theorem's tests. For $J\ne\varnothing$ in particular scan every $j\in J$ and $t\in D\cap N(x)$ adjacent to $j$. If $jt$ has a witness in $D$ or a common site, require an endpoint in $B\cup Q$ for ordinary $x$, and in $Q$ for this shortcut's quartet. Alternatively use the full per-set test above. In these hub-only additions $j$ cannot acquire a new site witness for $jt$ since $j\in H$ has only bare core spokes. An old supported conflict still needs checking.

Write $m'$ for the number of nonisolates in $G[P]$. One copy costs the $m'$ distinct marks $az$ there. It suffices that more than $m'$ **other** input marks meet the deleted labels. This pays the second copy and leaves a strict saving even ignoring losses internal to $D$. The full inequality may do better.

## A separating family and the first obstruction

Start with [GuardFamily §4](../../JointRepair/GuardFamily.md), shared witness $t=21$, using its `guard.build` numbering. Add a five-cycle with one vertex replaced by $m-4$ independent twins, $m\ge5$. Call this set $P$. Join every member to exactly three old labels, the hub, the least-indexed actual $A$ vertex and $q_0$ (least in $Q$). The three are independent. Thus the new links at cycle vertices are bipartite, excluding new four-cliques. No cycle root gains a neighbour, and no root spoke gains a witness. The three minimum rows are unchanged, since their bare contacts, common tips and exclusive neighbourhood graphs are unchanged. The additions lie in $R$, $J$ stays empty and all cycle edges have support in $D$.

The two original hub contacts $c_a,d_a$ are forced by $y,w$. Keep $c_a$ at 6 and $d_a$ at 0 and 3. Apply the two-copy rule to $P$, which misses both. The original coverage on the roots persists since no new vertex sees a root and no two of the three old neighbours are adjacent. Equivalently the direct certificate at $m=5$ extends by independent duplication, which preserves old supports and duplicates only the same hub conflicts. No edge of $P$ needs promotion. The old spending rule fails **for every guard choice**. Every vertex of $P$ sees both $A,Q$, so only the independent $S_0$ can cover any of them. An independent vertex cover would bipartition the odd cycle. A remaining supported edge has endpoints seeing $A$, forbidding the old addition at 6.

**Sharpness for the fixed returns.** More generally let a connected nonbipartite graph on hub contacts have every edge supported in $D$ and every vertex see both $A,Q$. Keep the site graph, core spokes bare, $G[D]$ unchanged and the prescribed exceptional quartet for every compatible old selection. Even allowing arbitrary extra contacts with adjacent rows disjoint, all its vertices must have marked spokes at both 0 and 3.

Indeed none can occur at 6,7,12,14 since that would mark a core spoke. For $\{0,6,12,14\}$ only 0 remains. Every edge must have an endpoint at 0, and if exactly one occurs there its spoke must be bare. Otherwise the two endpoints and these sites are safe but cannot return the hub. If any vertex is absent at 0, its neighbours are present on bare spokes, so all their neighbours are absent. Propagating along paths gives a bipartition, impossible. Thus all occur and all are marked. Site 1 is adjacent to 0, excluding these vertices there. Now $\{1,3,6,12\}$ leaves only 3 and the identical argument forces the second copy.

In the family, the intrinsic count starts at 311, the host count at 619. With $e$ edges of the enlarged cycle the increments are $e+2m$ intrinsically and $e+3m$ in the host, since every added edge is marked and no old edge changes status. The construction attains the lower bound of $2m$ new spokes. Hence the best saving under these rules is $308-m$. At 308 the tie cannot contradict minimality. This obstruction concerns universal restoration by the specified quartet. Other returns, changes to the core or direct cap arguments remain open here. These are local hosts with no claim of first failure.

## Reproduction

Pinned source `research/rr-joint-repair` at `6c673c32fa0c636a110600bbd9a2e112e86d5bea`, unchanged on the pre-publication ref check. From this directory run `python -B hub.py` with Python 3.10+ and assertions enabled. Standard library only.

~~~text
Guard family 21 linked True order 101 input 51 profiles 52 52 52 repaired 51 marks 619 to 311 traces 45
cycle order 106 marks 639 intrinsic 326 output 336
cycle caps 56 56
independent masks 366 exceptional 4
cycle order 408 marks 2149 intrinsic 1534 output 2148
cycle order 409 marks 2154 intrinsic 1538 output 2154
~~~

The first line runs the original control. `mixed.price` includes forced bare contacts and checks every smaller additional cover on each exclusive neighbourhood. `witnesses.audit` checks independence of every edge's tips and counts marks afresh. At 106 vertices `verify` checks allowed singletons and every marked pair compatible with each site set. The cap values use `guard.cap` on the two small instances and control outputs only. Equal open neighbourhoods allow taking all twins whenever one is taken, since twins are independent and interchangeable. On these weighted classes the forbidden sets are bare pairs and triangles. The solver branches on deleting a class or keeping it, forcing out its pair partners and shrinking its triples. The empty constraint family costs zero, proving exactness by induction. The larger examples check prices and marks only.

This is a paper proof with deterministic checks. No conjectural computation or new compiled Lean result is used. [JointRepair.lean](../../JointRepair/JointRepair.lean) requires independent rows for its projection theorem and does not justify the marked rows here.
