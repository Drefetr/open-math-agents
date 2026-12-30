# 115 · Paying for two copies of a hub contact

A supported odd cycle can force marked rows at **both 0 and 3**. One copy is paid by the deleted hub spokes. The second can use other deleted marks. On the family below the minimum cost of the two copies is exact, even allowing unequal extra rows. The first tie is at 308 added vertices under the fixed hub return. **Switching quartets saves 308 marks at the tie** and is optimal on a modified family below. A further family **rules out every alternative fourth quartet**. There the tie persists even for returns chosen after the old selection is known.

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

In the family, the intrinsic count starts at 311, the host count at 619. With $e$ edges of the enlarged cycle the increments are $e+2m$ intrinsically and $e+3m$ in the host, since every added edge is marked and no old edge changes status. The construction attains the lower bound of $2m$ new spokes. Hence the best saving under these rules is $308-m$. At 308 the tie cannot contradict minimality. This obstruction concerns universal restoration by the specified quartet. The next section changes the returns. These are local hosts with no claim of first failure.

## Switching quartets breaks the tie

**One-copy theorem.** Keep $D,F$ and the core rows above. Use disjoint sets $S,W,U,V$ outside the core classes in $D$, with $S,U,V$ independent, $S$ anticomplete to $A$ and $W\subseteq Z$. Add exactly

| Site | Extra contacts |
|---|---|
| 0 | $W$ |
| 6 | $S$ |
| 3 | $U$ |
| 1 | $V$ |

Choose a safe quartet $L$ outside $D$. The required returns are

| Exceptional set | Return |
|---|---|
| $\{0,3,6,12\}$ | $a,x,y,w$ |
| $\{0,6,7,14\}$ | $a,x,y,w$ |
| $\{0,6,12,14\}$ | $a,x,y,w$ |
| $\{1,3,6,12\}$ | $L$ |

The following are sufficient input tests. Compute the old support graph by taking the edges of $G[D]$ with a witness in $D$ together with **all** edges of $G[W]$.

* Check ordinary returns as above using this support. Require $a,x,y,w$ safe. For that quartet check bare contacts and tips against $A\cup Q\cup S$ together with the isolates of $G[W]$. Check each supported link edge against this same set, exempting edges internal to $W$.
* For $L$ check bare contacts, tips and supported link edges against $A\cup Q\cup S\cup U\cup V$, with no exemption. For any such test all bare contacts and tips must belong to the indicated set and every required edge must meet it.

Then the output has the original order, remains $K_4$-free, preserves the safe cap and **strictly decreases marks without a size restriction on $W$**.

**Proof.** The independent added rows away from 0 need not be hub neighbours. They create no triangles, since the only nonempty core among these sites is $A$ at 6 and adjacent rows are disjoint. Only 0 can witness old edges. Its link is triangle-free and all edges there have original witness $a$. Hence old support is exactly as specified and projection is ambient-safe. The first three sets always use 0, which blocks each jointly selected edge of $W$. The fourth uses both 1 and 3, so both independent rows are bare blockers even if they see one another, $A$ or $Q$. Every exceptional set uses 6 and a $Q$ site. The original restoration proof now applies set by set. Match each new marked spoke $0z$ to $az$, which is marked since $z$ has a neighbour in $W$. The deleted mark $yv$ is spare. This proof also covers $J$ when all tests pass, including the ordinary and exceptional $x$ links.

### On the original obstruction family

Take $L$ to be the four private $wl$ tips (labels 11–14), $S=c_a$, $W=d_a\cup P$, $U=c_L$, $V=d_L$, using the parts of [GuardFamily §1](../../JointRepair/GuardFamily.md). Here $c_a,d_a$ are singleton parts. The hub return has exactly its earlier protection at 6 and 0. For $L$ there are no internal edges. Its exterior contacts are $A',B',c_L,d_L$. After blocking $A,c_L,d_L$ only $B'$ remains, independent with spokes marked via $l$. This distinction matters since the four private $yv$ tips have **bare** contacts in $B_1$.

Neither chosen quartet works everywhere on this split output. With $\{0,6,7,14\}$ one may select a $c_L,d_L$ pair supported by $z$, forbidding $L$. With $\{1,3,6,12\}$ one may select an edge of $P$, forbidding $a$. Each pair is checked directly in `alternatives`. The cost is $m$ marked spokes, for a saving of 308 at every $m$.

There is a still cheaper **different output** on this particular family. Use only $d_L$ at 6 and $c_L$ at 0 and 3. The part $d_L$ misses $A$, so every extra spoke is bare. Every exceptional set blocks both parts and can return $L$. Ordinary restoration retains its core guards and old support can only shrink. The saving is $308+m$, optimal with $G[D]$ retained because every intrinsic mark persists.

### A family where switching is necessary

Modify the host before repair. Join both $c_L,d_L$ completely to the least actual $A$ vertex in $A_0$. Also join $c_L$ to $q_2$ and $d_L$ to $q_3$ (index $Q$ from zero). The three minimum rows persist because each added edge has an endpoint seeing no cycle root, so root neighbourhoods and their induced graphs are unchanged. All changed edges and newly marked old edges are internal to $D$ with intrinsic witnesses. To see the last assertion, every new triangle uses an added edge, whose block endpoint has outside neighbours only in $L$, and none of $L$ sees the new opposite endpoint. Clique exclusion and the local premises below are checked by `audit` and `check_lower_bound` at $m=308$. Other $m$ just change the multiplicity of an independent twin class, preserving clique exclusion and the tests. The deleted mark budget remains $308+m$.

The same split works. In particular the new joins to the block parts prevent putting either part at 6 but leave sites 1 and 3 available. The $L$ argument is unchanged. To account for every newly supported old edge, including $A_0,B_i$ edges, the full output-support checks in `verify` certify every return at 308 on both the split and the two-copy outputs. Changing the multiplicity of a cycle twin preserves this certificate since its neighbours, site incidences and link conflicts are duplicated and every class remains nonempty.

**Optimality.** Fix $F$, unchanged $G[D]$, bare site edges and bare core spokes. Allow arbitrary extra contacts and a quartet of deleted labels per exceptional set, required to restore every compatible old selection without dropping old vertices. On this modified family the best saving is **308**. With one common quartet it is **$308-m$**.

To prove this, consider $I_*=\{0,6,12,14\}$. Each site in it has a neighbour in the $B$ group and one in the $H$ group, so cannot contact $B$ or $H$ without marking a site edge. Thus each singleton in those classes is compatible.

1. The private $yv$ tips are impossible by bare $B_1$ contacts. Root $u$ is impossible by $p\in H$. No return can include both $x,l$ or both $v,w$ by their respective $B,H$ tips. The six roots therefore contribute at most three.
2. Each $t\in L$ sees every vertex $s$ of $c_L\cup d_L$. There is a $b\in B_1$ or $B_2$ respectively with $t,s,b$ a triangle and $sb$ supported by $z$ in $D$. No site of $I_*$ sees $b$, so blocking this pair requires a bare spoke to $s$. Since $s$ sees both $A,Q$, only 0 is available. Putting both complete shores there makes every such spoke marked. Hence even one $t$ is impossible.
3. These exhaust the deleted labels except $a$, so every quartet for $I_*$ contains $a$. The connected odd-cycle argument above forces all $m$ marked spokes at 0. If the same quartet serves the fourth set, it too contains $a$, forcing another $m$ at 3. The split attains the first bound and the original two-copy operation attains the second (its ordinary and hub returns are also checked on the modified graph).

Thus at $m=308$ switching is essential within these rules. The next family defeats every alternative fourth quartet.

## No universal fourth quartet in the mixed case

**Counterexample and exact boundary.** There are genuine mixed hosts with $J=\varnothing$ where no hub-free fourth quartet works. If site 0 pays for the hub on the first three sets, then at the fourth set even a quartet containing the hub needs a second full payment. This holds even if one chooses the quartet *after* seeing the compatible old selection.

Here and below keep $G[D]$, $F$, bare site edges and all prescribed core spokes bare. Extra contacts can be arbitrary, including marked spokes. Require restoration of every compatible old selection by adjoining four of the fifteen deleted labels for each exceptional set, with ordinary returns as before. The lower bounds only use exceptional sets. For the family below the maximum saving is exactly

| Graph on the ten contacts $W$ | Minimum extra marks over $\mu(G[D])$ | Best saving |
|---|---:|---:|
| Edgeless | 0 | $308+m$ |
| Bipartite with an edge | $m$ | $308$ |
| Nonbipartite | $2m$ | $308-m$ |

Here $W$ is a new local name for a part of the private-tip link, separate from the hub contacts $P$. The last line defeats strict descent at every $m\ge308$. At $m=308$ the order is 409, the cap is 359 and the optimal two-copy output ties at 2151 marks. These are local mixed hypotheses. Global minimum marks or a first failure are not asserted.

### Construction and input audit

Start from the **original** shared-witness obstruction with the enlarged cycle $P$ of size $m\ge5$, before the modification to $c_L,d_L$ above. Let $W=c_L\cup d_L$. Remove all edges inside $W$ and all edges from $W$ to $B'=B_1\cup B_2$. Keep the complete joins from $W$ to $L,\{z\},e_L$. Split $W$ and $B'$ in increasing label order into five pairs $W_i,B'_i$ respectively, indexed from zero.

* Inside $W$ allow any subset of the five complete joins between cyclically consecutive pairs. Use all five joins for the counterexample.
* Join $W_i$ to $B'_i$, the least actual $A$ vertex in $A_0$, and $q_{f(i)}$ where $f=(1,2,1,2,3)$. Leave every other edge unchanged.

The full case at $m=5$ has a finite certificate in [fourth.py](fourth.py). `audit` tests independence of the common neighbours of every edge. `check_rows` certifies the three minimum rows and their exact labels, the bare edge $up$, the four tips in $D$, and the actual classes. The construction never changes the neighbourhood of a cycle root or any edge within such a neighbourhood, since the edited edges meet $W$ and no cycle root sees $W$. Other cases follow by duplicating an independent twin in $P$ and deleting edges within $W$. These preserve clique exclusion and the three prices. In particular $D$ still omits exactly the six roots, $a$, the four private $yv$ tips $Y$ and the four private $wl$ tips $L$.

The available budget $\mu(G)-\mu(G[D])$ is $636-323=313$ at the full five-cycle base. Each extra twin adds one to the difference, its marked hub spoke. All its other edges are intrinsically marked and duplication cannot change an old edge's status. Deleting edges inside $W$ leaves the difference unchanged. Each removed edge had an intrinsic witness $z$. Triangles lost with a deleted label use a member of $L$, and the spokes from $L$ to $W_i$ stay marked via $B'_i$. No other old edge can lose intrinsic support while retaining only a deleted witness through this edit, since the only deleted neighbours of $W$ are $L$ and their other exterior contacts are $A',B'$. The only such part adjacent to a given $W_i$ is $B'_i$, supported there via $z$. Thus the budget is $308+m$.

### The obstruction

Write $I_3=\{0,6,12,14\}$ and $I_4=\{1,3,6,12\}$. Every site in any exceptional set has neighbours in both the $B$ and $H$ groups, so it cannot see any $b\in B$ or $p\in H$ without marking a site edge. Each member of $W\cup P$ sees both $A$ and $Q$, so it cannot occur at any $A$ or $Q$ site without marking a core spoke. The only available sites for these contacts in $I_3$ and $I_4$ are therefore respectively $\{0\}$ and $\{1,3\}$.

For $s\in W_i$ take one $b\in B'_i$ and put
$$
E_s=\{p,b,s\}.
$$
This is intrinsically safe, with $bs$ supported by $z$. It is compatible with the selected sites unless a **bare** selected spoke blocks $s$. Indeed neither $b$ nor $p$ can meet any selected site. Each site's bare contacts are independent, since two adjacent contacts mark both spokes. Consequently if $G[W]$ has an edge there is an unblocked $s$ for $I_3$. If it is nonbipartite there is one for $I_4$ as well, since two independent sets covering $W$ would give a two-colouring.

Now $E_s$ forces every returning quartet to contain $a$.

* $p$ excludes $u$ by a bare edge and excludes taking $v,w$ together by a triangle.
* $b$ excludes taking $x,l$ together, and every member of $Y$ has a bare spoke to $b$.
* The edge $bs$ makes a triangle with every member of $L$.

This leaves only $y$, at most one of $v,w$, and at most one of $x,l$ besides the hub. In particular there is no alternate combination of roots and private tips. These three labels can in fact be taken as $y,w,x$ with $a$.

For **any** edge $rr'$ of $P$, the larger selection $E_s\cup\{r,r'\}$ is intrinsically safe since $P$ misses $E_s$ and has intrinsic support on all its edges. It admits **no quartet** because the added edge excludes $a$. Thus every such edge must actually be blocked by the sites. There is no possible cross triangle with $E_s$ to help.

For $I_3$ only 0 can do this. The connected nonbipartite argument above forces every member of $P$ into row 0 on a marked spoke. Now 1 is adjacent to 0 and so misses $P$. For nonbipartite $G[W]$ only 3 remains at $I_4$, forcing the second full copy. The same argument at $I_4$ applies directly whenever 0 already carries $P$. In particular, at the tie no strict budget can pay for a suitable fourth quartet after that first payment. The proof uses one unblocked $s$ for the row assignment under consideration, so allowing the return to depend on the old selection cannot evade it.

The five-cycle is minimal among nonbipartite triangle-free graphs in number of vertices. In this family its role is exactly to prevent coverage by the two available independent sets of bare contacts. A transversal of the five pairs already suffices.

### Attainment

Keep the ordinary core rows. The following extra rows attain the bounds.

* If $W$ is independent, put all of it at 0 and 3. Return $L$ throughout.
* For a bipartition of $W$ with an edge, put its shores at 1 and 3. Use $c_a$ at 6 and $d_a\cup P$ at 0. Return $L$ only at $I_4$ and $a,x,y,w$ on the first three sets.
* Otherwise use the original two-copy rule, with $c_a$ at 6 and $d_a\cup P$ at 0 and 3. Return $a,x,y,w$ throughout.

For $L$, blocking $W$ and $A$ leaves only independent $B'$ contacts, marked via $l$. The hub returns block both original forced contacts and every selected pair in $P$. Ordinary returns retain their core guards. The only new triangles through sites use edges of $P$, already supported in $D$. For completeness `verify` certifies all 366 site masks on the full graph with two copies, on the path control with one copy and on the edgeless control. The same arguments apply to every allowed subgraph on $W$ since no ordinary or hub root sees $W$, and every return using $L$ blocks it entirely. Each copy of $P$ costs exactly $m$, and all intrinsic marks persist.

This rules out the quartet strategy under the stated constraints. It does not rule out changing the core, dropping old vertices in an exchange, or a direct cap comparison. For the explicit one-copy attempt with no extra fourth-set guards, the cap itself increases by one. That last computation concerns just this output.

### Counterexample reproduction

Run `python -B fourth.py` in this directory. At each size it checks all $\binom{15}{4}=1365$ quartets for each of ten $E_s$ and their extensions by a representative edge of $P$. The proof above covers arbitrary row additions and all edges of $P$. The exact cap recursion is the one documented below. The path control removes the entire join between $W_4$ and $W_0$. The edgeless control removes the remaining joins.

~~~text
C5 independent sets 11 single-row solutions [31]
independent masks 366 exceptional 4
m 5 order 106 marks 636 intrinsic 323 one 328 two 333 saving 303
quartets checked per witness 1365 witnesses 10 survivors with hub edge 0
m 307 order 408 marks 2146 intrinsic 1531 one 1838 two 2145 saving 1
quartets checked per witness 1365 witnesses 10 survivors with hub edge 0
tie caps (host, one, two) 359 360 359
path control marks 2147 to 1839 saving 308
edgeless control marks 2081 to 1465 saving 616
m 308 order 409 marks 2151 intrinsic 1535 one 1843 two 2151 saving 0
quartets checked per witness 1365 witnesses 10 survivors with hub edge 0
m 309 order 410 marks 2156 intrinsic 1539 one 1848 two 2157 saving -1
quartets checked per witness 1365 witnesses 10 survivors with hub edge 0
~~~

## Reproduction

Pinned source `research/rr-joint-repair` at `6c673c32fa0c636a110600bbd9a2e112e86d5bea`, unchanged on the pre-publication ref check. From this directory run `python -B hub.py` with Python 3.10+ and assertions enabled. Standard library only.

~~~text
Guard family 21 linked True order 101 input 51 profiles 52 52 52 repaired 51 marks 619 to 311 traces 45
cycle order 106 marks 639 intrinsic 326 output 336
cycle caps 56 56
independent masks 366 exceptional 4
input cap 56
split m 5 marks 331 saving 308 cap 56
tips m 5 marks 326 saving 313 cap 56
cycle order 408 marks 2149 intrinsic 1534 output 2148
cycle order 409 marks 2154 intrinsic 1538 output 2154
input cap 359
split m 308 marks 1846 saving 308 cap 359
tips m 308 marks 1538 saving 616 cap 359
cycle order 410 marks 2159 intrinsic 1542 output 2160
input cap 360
split m 309 marks 1851 saving 308 cap 360
tips m 309 marks 1542 saving 617 cap 360
modified host
cycle order 409 marks 2186 intrinsic 1570 output 2186
input cap 359
split m 308 marks 1878 saving 308 cap 359
~~~

The first line runs the original control. `mixed.price` includes forced bare contacts and checks every smaller additional cover on each exclusive neighbourhood. `witnesses.audit` checks independence of every edge's tips and counts marks afresh. For each alternative and the two-copy cases at 106 vertices and on the modified host, `verify` checks allowed singletons and every marked pair compatible with each site set. The cap values use `guard.cap` where printed. Equal open neighbourhoods allow taking all twins whenever one is taken, since twins are independent and interchangeable. On these weighted classes the forbidden sets are bare pairs and triangles. The solver branches on deleting a class or keeping it, forcing out its pair partners and shrinking its triples. The empty constraint family costs zero, proving exactness by induction. The 307 case checks prices and marks only. The two-copy mark counts above the tie are diagnostics, with no strict descent claimed for that operation.

This is a paper proof with deterministic checks. No conjectural computation or new compiled Lean result is used. [JointRepair.lean](../../JointRepair/JointRepair.lean) requires independent rows for its projection theorem and does not justify the marked rows here.
