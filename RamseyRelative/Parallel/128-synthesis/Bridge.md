# The mixed matching on one host

All section references by number use the [inventory](README.md) and its [pins](Sources.json). We use JointRepair at the parent. The argument below is on paper except for the explicitly identified Lean implications.

## What comparison buys

In a finite simple $K_4$-free graph an edge in a triangle is marked. A safe set avoids triangles and bare edges. Write $S$ for maximum safe size and $\rho$ for maximum on a specified set using the original marks. A restriction may lose witnesses, so $S(G[U])\le\rho(U)$. An edit that creates a witness can reverse the safety implication. Check it separately.

Write $M(r)=R(3,r+1)-1$, $M(0)=0$ and $\Delta_j=M(C)-M(C-j)$. At a least failing cap restrict to $n=M(C)+1$ and minimize the number of unordered marks globally at that order with $S\le C$. Smaller-cap induction gives **order only**. If an actual output is four-clique-free, loses $P$ vertices and has cap $C-j$ for $0<j\le C$, then $P\ge1+\Delta_j$. At zero loss of order and cap a strict mark decrease suffices. A tie by itself proves nothing. We do not assume a secondary optimum. In particular the maximum-bare choice for 102 in 111 Bridge §1 cannot be silently combined with a different tie break.

A signing splitting every triangle proves comparison directly by keeping all bare edges and one sign. Use 111 Bridge §§1–2, LossNine, JointRepair Minority §5 and 103 Pairs for the inherited paper bounds. Comparison holds through twelve. At thirteen a minimum-marked failure has at least seven vertices of marked degree zero. An ambient pair return of cost nine requires $C\ge15$. In the mixed range we use one-step gains at least four and
$\Delta_2,\ldots,\Delta_6\ge 8,13,18,23,29$ respectively. These are free Ramsey inputs. No prepared graph, signing or label correspondence follows from equality.

## Joint consequences before counting tips

Assume three disjoint edges in **one link** with minimum ambient pair rows of sizes 10,9,9. Each row contains its roots and permits both to return to every ambient-safe selection outside it. By MixedRows §§1–3 orient the alternating cycle as $x,u,y,v,w,l$ around $a$, with rows $I,J_9,K_9$ at $ux,yv,wl$. The active crossings are $uy,xl,vw$. Set
$$
D=V\setminus(J_9\cup K_9),\quad R=D\setminus I,\quad L=n-|R|,
\quad H=D\cap T_{vw},\quad T=D\cap T_{ux},\quad J=H\cap T,\quad Q=T\setminus H,
$$
where $T_{rs}=N(r)\cap N(s)$. Here $L=19$ or $20$ and the nines intersect exactly in $a,v,w$. The union lower bound uses the joint sites and mark comparison, not the bare numerical sum 28. The Lean development of 127 derives the mixed structure from Mixed.Failure and Mixed.Input. The simpler entry point in 126 takes the oriented witnesses and $L\ge19$ as hypotheses.

Each nine leaves $n-9=M(C)-8$ vertices at cap $q=C-2$. On $D$ add one site on the independent row $H$. Without it return $y,l,v$, with it also return $w$. This leaves $n-14$ vertices at cap $C-3$. Comparing orders forces
$$
\Delta_2=8,\quad \Delta_3=13,\quad
M(q-1)=M(q)-5,\quad M(q+1)=M(q)+4,\quad M(q+2)=M(q)+8 .
$$
All three hosts attain their respective order bounds. This proof needs no tip count. Consequently 125 applies to **every** triangle-free extremizer at $q$ regardless of whether any of the three hosts is signable. In particular minimum degree is at least seven and no trace of size two or three on a neighbourhood repeats outside the closed neighbourhood. Indeed two repeats together with the centre give an independent triple (a common neighbour forbids adjacency), with two equal pair intersections. The 125 replacement would gain nine. A signing on a nine remainder would give two such extremizers on its actual labels. The one-site host has rank $q-1$, so the same trace conclusion does not follow there. Excluding the window would eliminate **all** mixed matchings, including the lower-tip cases.

## The precise fixed return

On either $(r,c)=(u,y),(x,l)$ put $P=D\cap N(r)$. Use all ordinary edges of the link on $P$ as $E$ and only those with a common neighbour **in D** as $B$. Start $X$ at contacts seeing $c$ or bare at $r$ in the original graph. Close under $X E B\subseteq X$, meaning that from $x\in X$, $xy\in E$, $yz\in B$ insert $z$. No support outside $D$ pays for the second step.

A row $U\subseteq P$ must isolate every seed in $E[U]$. For each $B$ edge either both ends belong to $U$ or one is isolated in $E[U]$ and belongs to $U$. Every forced isolated vertex excludes its neighbours, hence the next supported step forces an isolated vertex again. Conversely if $X$ is independent take $U=P\setminus N_E(X)$. Every point in $X$ is isolated there, and an omitted endpoint forces the other into $X$. This proves the criterion even for rows containing edges.

In 126 the seed uses a triangle $rcz$ where 127 uses adjacency $cz$. On $P$ they agree given $rc$, supplied here by the active tip. [Bridge128](Bridge128.lean) proves the row equivalence, composes 127 row_iff with 126 mixed_rows_contradiction, and concludes **both** closures contain an edge. It does not identify the two packages of host assumptions. In particular 127's Frame.extra requires a partner contact where 126 Ordinary.crossing requires identity of the paid root. We let 126 derive Ordinary from its own hypotheses.

Indeed an admissible arm adds a site beside the $H$ site, nonadjacent to it. A selected arm site excludes isolated contacts by bareness and excludes pairs internal to its row by triangles. A promoted old edge already had witness $r$ in the host. Thus the return uses ambient paid rows, with a separate test for supported edges. The output loses 13 at cap $C-3$, impossible. The contradiction rules out this fixed return. Adaptive returns can still work. With five tips, 127 Exceptional.dichotomy also locates simple paths of length 3, 5 or 7 on both arms. It supplies neither disjoint witnesses nor a successful guard.

## A common reduction for both union sizes

Write $h=|T_{ux}|$ in the full host. At five, Twenty §3 and 127 force, up to reflection, the sole private nontip $p$ of the ten, with $up$ bare, $p\in H$, $xp$ absent. Thus $D\cap I=T\sqcup\{p\}$ and $|T|=L-16$. In particular the four-exterior-tip hypotheses of many papers need $L=20$. At 19 the extra repeated nontip cannot consume the only private slot, so the repeated nonroot is a tip. MixedRows §6 gives crossing prices at least eleven in the five-tip case.

**Extension of 118.** Whenever $D\cap I=T\sqcup\{p\}$ with these bare-contact properties, including the single private exclusive case of 121 §5 after reflection,
$$
 |Q\cap(N(y)\cup N(l))|\ge2.
$$
This does not require four exterior tips. If at most one such point exists, remove it if present. Add three sites on $H,(N(u)\cap R)\cup\{p\},N(x)\cap R$, joining just the last two. The old arm contacts are independent by ambient return off $I$ (any link edge there forms an ambient-safe pair via its root). Bareness separates $p$ from the old $u$ contacts. The two arm rows are disjoint because every common tip was in $I$. No triangle uses a site.

Return $y,l,v$ always, $w$ with the first site and the corresponding arm root with a selected arm site. At most one arm is used. Its remaining neighbours lie in the independent tip set $T$ and are marked via its mate. No retained tip sees its partner, since $J$ misses both partners by the two paid rows, and we deleted the only possible provider in $Q$. Old crossing tips are guarded. Chord tips are outside $D$ by MixedRows §2, including the possible extra repeated witness at 19. The paid crossing $vw$ is guarded when needed. Thus the same old selection takes three more roots than sites, at net order at least $n-13$, impossible. This proves $|J|\le2$ at five and 20, **at most one** at five and 19, and at most one in the four-tip single-private case at 19.

**Shorter paths at 19.** In all three single-private situations just considered, the only possible link edges go from $T$ to old contacts in $R$. The tip shore is independent by clique exclusion and $p$ is isolated at $u$ and absent at $x$. The blocked closure gives an odd alternating walk between seeds by 127 walk_iff. To see this directly, join two derivations from seeds by the final link edge, reversing the second derivation. Every even step remains supported. Repeated vertices cut out even-length segments by bipartiteness, so shorten to a simple path with the same parity requirements. Both ends see the partner since no incident spoke is bare. Length one would give a four-clique with root and partner. One end lies in $Q$ and one in $R$, hence both partners occur. An odd path of length $2k-1$ uses $k$ distinct tips. At union 19 with $|T|=3$ the lengths are therefore **3 or 5** on each arm, also for 121's single-private case. At 20 with five tips the upper bound is 7. The provider count and partner coverage together allow distinct representatives for the two partners, but do not force distinct endpoints of the certified paths.

### Remaining placements from 121

Counts below are private exclusive counts on the ten, up to reflection. At 19 orient the repeated nonroot $d$ into $I,J_9$ as in 121 §5, so the private end is $x$. The $6-h$ slots are left after the ends, tips and compulsory partners. MixedRows bounds each arm by two extra slots and forces at least one private exclusive at 19.

| Union | Ambient tips | Remaining data and tests |
|---|---:|---|
|20|4|Split $1+1$ or double $2+0$. Except for a bare opposite contact the split forces a link edge on each arm with distinct contacts into $Q$. The double forces the pentagon with all four nonpartner vertices seeing $Q$. Both tests need at least two unshared tips.|
|19|4|If $d$ is exclusive it is at $u$ and the single private point at $x$ is bare on the opposite crossing. If $d$ is a tip there is a double at $x$, two unshared tips and a length-three clean path.|
|20|3 or 2|Respectively $2+1$ or $2+2$, with $h-1$ exterior tips. The second arm need not be clean.|
|19|3|$d$ exclusive at $u$, two private exclusives at $x$, two exterior tips. Use the reflected double test. No lower count fits.|

For the four-tip clean double with $|Q|=2$, 121 §§6–9 requires simultaneous witnesses on a selected maximum. At 19 work on $R$ plus the clean endpoint, retaining the protected edges. If $s,t$ opposite and clean tips are selected, returning a set $Y$ of eligible witnesses requires $|Y|\le s+t-2+\tau(Y)$ with the mixed-conflict cover on the remaining selection. At 20 a shared tip can replace the old clean tip. Ignoring it invalidates the exchange. Neither the five-tip cut of 124 nor the different price pattern of 123 settles this table.

## Which guards survive the examples?

Fix the exterior and all rows before testing site lists. For independent rows disjoint across site edges the ordinary lifting test leaves four exceptional lists. A separate quartet for each list (113) suffices. On a putative excess selection one may instead discard $d$ old points and return $4+d$ labels. Hence with three permanent returns, each compatible $k$-label extension needs cover cost at least $k$ on that **same** selection (114). The order of quantifiers is every legal design, some excess selection, every eligible extension. The selection can change with the design. With shared tips include the extra supported pairs at $x$. The matching and incidence tests of 112 use their own disjoint-tip and prescribed-contact hypotheses.

For disjoint adjacent rows allowing internal marks (115), count marks as intrinsic exterior marks plus distinct newly promoted exterior edges plus the sum of nonisolated row vertices over sites. Check all promoted pairs even for unselected sites. Strict descent fails at equality. Blocker in 122 defeats even unrestricted spending under adjacent disjointness on the fixed template. Sharing a contact on sites 4 and 14 creates a triangle, promotes their site edge and permits new site selections. The separate cap check in Shared is essential. Its six extra marks over 594 still give 600 below 1165. This is compatible with the obstruction and with the different tie family of 115.

The linked family instead admits one-edge erasure (116), unchanged-exterior rerouting or exchanges (117), the known hub repair, and joint erasure (120). In particular failure of a fixed independent guard or two simultaneous paths cannot imply failure of all rewiring. A shared sole witness does not alone authorize an erasure. Every destroyed triangle must still block the relevant old selection. In 119 the three independent guard classes obey different exclusions. With its notation $|X|\ge\beta(X)+C-4-r-g_*$, where $r=\rho(W_0)$ and $g_*$ uses simultaneous support in $D$. At equality the residual and the two maxima must coexist. This does not force strict loss. In 120, signs and exchanges live on the specified remainder or one-site graph. Projecting a witness into $D$ needs an actual surviving common neighbour.

For a 124 cut $D=L'\sqcup R'\sqcup P$ with $H\subset R'$ (allow equality), no crossing ambient bare edge or triangle in the two retained blocks, put $i=\rho(L')$ and $j=\max_E(|E|+[E\cap H=\varnothing])$ over ambient-safe right sets. Then $i+j\le C-3$. With $m=\min(i,j)\ge1$, $b=\max(i,j)\ge3$, its §5 gives
$|P|\ge m+2+\beta+k_0$.
Here $\beta=1$ for $m\le2$, otherwise $[b>m]+[b\ge m+3]$, and $k_0$ counts distinct rank-preserving restorations, at most one per side. This follows by comparing the two orders totalling $n-14-|P|+k_0$ with $M(i)+M(j)$. The required bound is $M(C)\ge M(m)+M(b)+m+15+\beta$. At $m\ge3$ promote to prepared ranks $m+2,b+1$ and double merge (110), gaining $12+\min(m+2,b+1)+2$. For $b\ge m+3$ instead gain 13 at $m+3$ and merge ordinarily with $b$ for another $m+4$. At $m=1,2$ use the four- and five-step gains and $M(1)=1,M(2)=5$. Equality needs full orders and tight rank sum. The cut calculation itself needs only the paid returns and the numerical merge. The later guard variations need their actual trace hypotheses. Neither the cut nor compatible tops have been forced.

## The global gap

In 123 the supported union of whole triangle components must span, the marked graph must be connected and spanning, weak edges absent and doubles absent in the union. Expense is a singleton-cost inequality. Even there, a nine forces many links **without** two disjoint nines. Their triples cost at least 29 before overlaps, and without nines at least 30. The $9,10,10$ supplement has separate separated, two-guard and three-guard branches. It cannot be substituted for $9,9,10$. A necessary matching of witnesses in an optimized row does not select a cheap union. The first global gap remains forcing one affordable joint return or a strict same-order mark improvement on an actual failure, including weak, double and nonspanning cases. No general comparison follows.
