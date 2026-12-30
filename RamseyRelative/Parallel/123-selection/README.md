# 123 · Selecting links and charging the surviving supports

[The double crossing](Double.md) forces a private bare tip on each arm when the nine lies outside the double. It gives the simultaneous contact restrictions on those tips and a fifteen-site certificate for the marked cases.

The [supplement on one nine and two tens](NineTenTen.md) couples the four unions, gives supported-walk and witness-matching obstructions, and tests strict mark descent with up to two extra exterior roots.

**Paper result.** There is a uniform alternative to finding a mixed triple. In the spanning zero-double setting below, if any nine occurs in the component, **every** supported link has three disjoint expensive edges. At least
$$
 n-\lfloor15C/4\rfloor
$$
of the links have such a triple but **no two disjoint nines**, even allowing nonexpensive nines. Thus on each of these links every expensive triple costs at least 29 in separate minimum ambient prices. Without a nine some link has an expensive triple and every such triple costs at least 30. The bound is on a sum before taking unions.

On the actual support side, §4 gives a simultaneous matching requirement on reopened labels with the actual slack. In particular two separated tens in a link force exact intrinsic pair prices, avoidance between *all* optimal intrinsic and opposite ambient rows, and fresh witnesses on a common exterior. This does not establish an affordable return.

## 1. Host and inputs

Use finite simple $K_4$-free graphs. Mark edges on triangles. Safety excludes bare edges and triangles, $S$ denotes maximum safe size and $\rho(U)$ uses ambient marks on $U$. Intrinsic safety on a restriction implies ambient safety. Put $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta_j=M(C)-M(C-j)$ and $g=\Delta_2$. At the least failing cap take $n=M(C)+1$, $S(G)\le C$, minimizing marks globally at this order and cap. Smaller-cap comparison gives **order only**. Deleting $L$ vertices to leave intrinsic cap at most $C-j$ requires $L\ge1+\Delta_j$. At equal order and cap a strict mark decrease is impossible.

Assume the marked graph connected and spanning. Use a nonempty union $A$ of whole triangle components (triangles connected by shared edges), with support of order $s$. The displayed spanning result uses $s=n$. Connectivity of the marked graph alone does not make an individual triangle component spanning. Assume no weak marked edges (one tip) in the host and no doubles (two tips) in $A$. Every edge in $L_a=G[N_A(a)]$ belongs to $A$. This link is triangle-free, all its subsets safe by the hub, and its minimum degree is at least three. It is nonbipartite, since otherwise signing the spokes by the shores splits every touched triangle and erasing one sign lowers marks as in [111 Returns §4](../111-synthesis/Returns.md). Thus it has order at least eight. A shortest odd cycle is chordless and each of its vertices needs an outside neighbour, each outside point covering at most half the cycle rounded down.

Use [111 Bridge §§1,2,5–6](../111-synthesis/Bridge.md) and [103 Pairs §§1–4][P]. We have $C\ge14$, $\Delta_1\ge4$ and
$(\Delta_2,\ldots,\Delta_6)\ge(8,13,18,23,29)$ coordinatewise. In particular $n>15C/4$ from $M(13)\ge66$ and the four-point increments. These are numerical inputs from free Ramsey constructions. All sets below are on the single host.

Choose a maximum independent set $I_y$ of the full marked neighbours, $U_y=N_G[y]\setminus I_y$, $k_y=|U_y|-1$. A singleton returns off this row, so $k_y\ge4$. Expense of $uv$ means $k_u+k_v>g$. By [103 §1][P] some $L_a$ has a three-edge expensive matching under the hypotheses above, without prescribing a maximum global matching. For $e=uv$ write $T_e=N(u)\cap N(v)$. A minimum ambient row $X_e$ consists of the ends, all tips $T_e$, bare neighbours and minimum covers of the two marked links exterior to the opposite closed neighbourhood. Its price $\lambda_e$ is at least $1+g$. The singleton and adjacent-pair tests force these deletions for universal ambient return. Expense gives no upper bound on this price. Call prices 9 and 10 nines and tens.

## 2. Every link when $g=8$

Call a supported vertex low if $k_y=4$, strict otherwise. Each edge touching a strict vertex is expensive. We show every $L_a$ contains three strict vertices.

First record the low shape from [103 §6][P]. A minimum cover of $L_y$ needs four vertices, since a vertex in its independent complement sees three independent cover vertices and the cover spans an edge. At a low vertex this exhausts the cost. There are no bare neighbours or other marked link parts (each outside marked neighbour belongs to a triangle outside this part). The cover is $\{b,c,r,s'\}$ with edge $bc$. Each independent vertex sees $r,s'$ and exactly one of $b,c$. Both types occur, since otherwise the unused endpoint must see all three other cover vertices and the link is bipartite. Triangle freedom then forbids any other cover edge. Each type has at least two members by minimum degree at $b,c$.

**All members of $I_y$ are strict at a low $y$.** Suppose $z\in I_y$ were low. All three tips of $yz$ are in $U_y$. Off $U_y\cup U_z$ both roots return, so the two five-point rows overlap in at most one point. They already share $y$. Thus at $z$, $y$ is in the cover with all its link neighbours in $I_z$. This makes it one of the two vertices seeing all of $I_z$, of degree at least four, contradicting three tips.

Three independent low vertices cannot have a common row label. Otherwise the union costs at most 13 and returns all three (no inter-root edges), contrary to $1+\Delta_3\ge14$.

Suppose now $L_a$ has at most two strict vertices. Divide its low vertices into two classes.

* If $a\in I_y$, all three neighbours of $y$ in $L_a$ lie in $U_y$. Any vertex of $L_a$ has at most two neighbours of this class by the common-label prohibition, since its neighbours are independent.
* Otherwise $a$ is a cover vertex at $y$, so $y$ sees at least two strict vertices in $L_a$ from $I_y$. Each such $y$ therefore sees both strict vertices. This class is independent and has size at most two by the common label $a$.

In fact any three independent low vertices allow at most **one repetition in total** in their rows, by the same 13-point calculation. Write $B$ for the second class. Each member of $B$ has exactly two neighbours from its independent side, since there are at most two strict points. Thus $a$ is of type $b,c$ there, and its only other link neighbour in that low vertex's link is its cover partner. Equivalently each $v\in B$ sees in $L_a$ the two strict points and one first-class point $p(v)\in U_v$. These partners miss both strict points by triangle freedom. Conversely every first-class point missing all strict points must be a partner, since it has degree three with at most two first-class neighbours. At most four first-class points see strict points, by counting incidences.

If $B$ is empty this gives order at most six. If $|B|=2$, some partner $p$ has a first-class neighbour $f$ outside the partner set. Indeed with one distinct partner it has two neighbours in $B$ and needs a third, and with two distinct partners each has two first-class neighbours. Now $B\cup\{f\}$ is independent and its rows repeat both $a$ and $p$, impossible.

If $B=\{v\}$ the order-eight floor forces four first-class nonpartners, each seeing a strict point, with each strict point seeing two of them. Take a first-class neighbour $f$ of $p(v)$ and a strict neighbour $t$ of $f$. Take the other first-class neighbour $f'$ of $t$. Then $v,f,f'$ are independent with repetitions at $p(v)$ and $t$. This finishes the count.

Match three strict points to distinct neighbours outside those three. Each has at least one option and at most one has only one. For all three together, if independent they have at least three options, otherwise an adjacent pair has disjoint outside neighbourhoods totalling at least three by minimum degree and triangle freedom. Hall's condition holds. This proves the every-link assertion.

## 3. Counting the exceptional links

Let $H$ consist of the nines in $A$. By [103 §4][P] its matching number is at most five. By [Private §4](../../JointRepair/Private.md) its matching number inside each link is at most two. We bound the number of links attaining two.

Choose two disjoint nines in each such link, retaining multiplicities across hubs. The resulting multigraph has maximum degree at most $C$, since each incidence at $y$ uses a different neighbour of $y$ as hub and $N(y)$ is safe. By the Tutte–Berge formula as used in [103 Matching][M], choose $P$ with
$$
 |P|+\sum_{F\text{ component of }H-P}\lfloor |F|/2\rfloor=\nu(H).
$$
At most $C|P|$ chosen edges meet $P$. A nonsingleton component of order $r$ accounts for at most $Cr/2\le(3C/2)\lfloor r/2\rfloor$ more. Singletons contribute nothing. Hence twice the exceptional link count is at most $15C/2$. More precisely the same proof counts the sum of the local nine matching numbers, choosing a maximum in each link. Thus if $b_i$ counts supported hubs with local number $i$, then
$$
 b_1+2b_2\le\lfloor15C/2\rfloor,\qquad b_0+b_1+b_2=s.
$$

Any nine forces $g=8$, so §2 applies. In particular if $s>15C/2$ some link has an expensive triple and no nine at all. If $s>15C/4$ some link has no mixed triple even when expense is ignored. On every exceptional link the cheapest expensive triple either has sorted prices $(9,9,10)$ or sum at least 29, by the three-nine exclusion. For a mixed triple use [MixedRows §§1–3](../../JointRepair/MixedRows.md) with cycle $x,u,y,v,w,l,x$, rows for $ux,yv,wl$ of prices $10,9,9$ and union 19 or 20. [Guard §1](../../JointRepair/Guard.md) gives strict descent for its specified guards and safe quartet on the fifteen-loss domain. Neither the existence of those guards nor the existence of a mixed matching follows from these prices alone.

For $g>8$ there are no nines. A supplementary count in this case uses $b=\lfloor g/2\rfloor$. At most $\lfloor C|T_b|/6\rfloor$ supported links can fail to have an expensive triple, with $T_b=\{y:k_y\le b\}$. Indeed each such link has at least six members of $T_b$ by the same Hall argument, and each member lies in at most $C$ links. One can insert the applicable packing ceilings of [111 §5](../111-synthesis/Bridge.md), for example 34 for $b=5,C\ge23$. When the count is vacuous [103 §1][P] still supplies one link.

## 4. One optimization over the actual labels

For each expensive triple choose minimum ambient rows jointly. For **each** two- or three-pair subfamily $F$ let $D$ be its roots, $j=2|F|$, $X$ the row union and $J$ the crossing edges between different pairs with a tip off $X$. Use
$$
 Y=X\cup\bigcup_{f\in J}T_f,\quad R=V(G)\setminus Y,\quad
 L=|Y|=\sum_{e\in F}\lambda_e-\sum_{v\in X}(\#\{e\in F:v\in X_e\}-1)
       +\left|\bigcup_{f\in J}(T_f\setminus X)\right|.
$$
All roots return off $Y$. Each active $uv$ puts $v$ in the row of $u$ and conversely, since otherwise $v$ with an unpaid tip would block the ambient return. Distinct directed hits use different row-label incidences by triangle freedom. The formula also counts inactive repetitions and merged tips. Recompute on dropping a pair.

For intrinsic universal rows (return to every intrinsically safe set off the row) use their actual sizes and memberships in the same union formula. Restriction lifts to each row remainder and singleton tests still delete pair tips. A missing reciprocal hit $v\notin X_e$ at $u\in e$ requires $T_{vz}\subseteq X_e$ for **every** unpaid tip $z$ of $uv$, since otherwise $v,z$ still block. A cap-only deletion need not be a universal row.

For $P\subseteq Y\setminus D$ reopen $P$ and form traces on $R$ of all triangle-free $(C-j+1)$-sets in $G[R\cup P]$ expanded by choosing one witness there for every selected edge. Take all choices including repeated witnesses. Let $\tau_P$ be their transversal number, infinite for an empty trace and zero for an empty family. By [99 §§1,5][S] deleting $W\subseteq R$ gives the desired intrinsic cap precisely when it hits these traces. Indeed every surviving intrinsic set has surviving witnesses, and conversely. This formulation even allows reopening bare contacts since it tests the cap directly.

Minimize $L-|P|+\tau_P-\Delta_j$ over hubs, expensive triples, all minimum row choices, all four subfamilies and all reopenings. A value at most zero contradicts order. In fact for fixed roots allowing all reopenings makes the optimized loss independent of the starting rows, since any final deletion containing $D$ can be represented this way. We use the rows to obtain local necessary conditions on this optimization.

**Witness matching with slack.** Write $\sigma=L-1-\Delta_j\ge0$. Let $P$ be any independent set of deleted nonroots with no bare root contact and no tip of any edge on $D$. Use ambient starting rows. Make a bipartite graph with left side $P$, right side $R$. Give $p$ an option $z$ for each edge $pz$ in a root link with a witness $w$ in $R$. One may instead give the option $w$, even choosing separately between $z,w$ for every triple $(p,z,w)$. **Every such choice admits a matching covering at least $|P|-\sigma$ labels.**

Indeed for $Q\subseteq P$ reopen just $Q$ and delete all its options. Any new obstruction to universal intrinsic return would need a selected root-link edge. Old contacts at each root were independent. Two reopened labels cannot be adjacent, and for a new edge $pz$ its witness cannot be reopened either, by independence. One of $z,w$ was deleted for every possibility. Hence $|N(Q)|\ge |Q|-\sigma$ by order. Add $\sigma$ universal dummy options and apply Hall. In particular at equality both distinct contacts and, separately, distinct surviving witnesses are forced. This does not assert a simultaneous choice of disjoint triples.

There is a stronger conclusion when all possible new root-link edges use one fixed root $u$. On $R$ draw every option pair $zw$ for $P$. This graph is bipartite across $N(u)$ and its complement, since $u,p,z,w$ would form a four-clique if $uw$ existed. Every vertex cover can supply the choices above, so has size at least $|P|-\sigma$. By the bipartite matching theorem at least $|P|-\sigma$ **vertex-disjoint contact-witness pairs** occur. These pairs may serve repeated reopened labels. In particular they consume twice that many old labels when the bound is positive.

## 5. The first separated boundary

Take any two disjoint link edges $e,f$ costing at most ten each. There is the following dichotomy for every choice of their minimum ambient rows.

* An active crossing forces reciprocal hits. The rows share at least three labels. In the two-pair test the unpaid tip union has size at least $1+\Delta_4-|X_e\cup X_f|$.
* Otherwise the two prices are ten, $\Delta_4=18$, the union costs 19 and the intersection is exactly the hub $a$. Indeed the two rows already return four roots and both contain $a$. They miss each other's roots. A crossing would put **every** tip in both rows by the ambient pair test, impossible since the crossing belongs to $A$ and has at least three tips. Thus the two pairs are anticomplete.

Conversely anticomplete pairs are in the second case. In particular even a single missed direction (one row misses the entire opposite pair) forces this case. Three mutually separated tens cannot occur, as their union costs at most 28 against $1+\Delta_6\ge30$. Thus in any link matching priced at most ten, the graph joining pairs with active crossings has independence number at most two, and every nine is universal in it.

For separated tens let $Z_e$ be **any** universal intrinsic row for $e$ containing its ends. It contains the hub. Return $e$ first to an intrinsically safe selection off $Z_e\cup X_f$, then $f$ by ambient return since $X_f$ misses $e$. Hence
$$
 19\le |Z_e\cup X_f|\le |Z_e|+9.
$$
The optimal intrinsic price is exactly ten. Every optimum meets every opposite minimum ambient row only at $a$, in either orientation. In particular neither intrinsic optimum can contain the opposite roots. The two intrinsic optima also intersect only at $a$, by lifting the exterior to each separate remainder and using anticompleteness. This reasoning does not require reciprocal hits for intrinsic rows.

On the ambient union the slack in §4 is zero. Every nonbare exclusive cover label has no tip role on the four roots (the rows meet only at the hub and there are no crossings). Thus the witness matching holds on **every independent subset across both covers**, including a singleton. For the single-root strengthening, restrict to labels adjacent to just that root among the four. For a third matched pair, any endpoint $z$ missed by both rows satisfies
$$
 19+1+k_z-|U_z\cap(X_e\cup X_f)|\ge1+\Delta_5.
$$
Return $z$ first, then the two separated pairs by ambient safety. In particular a low such endpoint forces $\Delta_5=23$ and complete row disjointness. These are tests on one common remainder.

## 6. Scope and remaining obstruction

The no-weak hypothesis is retained for invoking 103's general expensive matching and its defect argument. The every-link proof at eight only needs multiplicity at least three inside the closed family, allowing weak edges elsewhere. Zero doubles supplies the link degree and low shape there. The exceptional-link incidence count, the exchange and the witness matching need neither thickness assumption. The separation argument needs a second tip on each possible crossing. Spanning supplies the cap range and the replacement of $s$ by $n$ in the counts. With that range assumed the local results and the counts in $s$ survive without spanning or connectivity.

The first missing implication is an upper bound on the optimized loss in §4, or a forced successful equal-order repair. Even when every cheap triple has been excluded on a link, a large family of distinct exterior supports may pay all the matching requirements. Nothing here forces a violation of Hall's inequalities or a successful quartet. The mixed case and the structural comparison remain open.

**Provenance and verification.** Paper proofs only. No computational exclusion, tested conjecture or new Lean result is used. Source branch research/rr-joint-repair was refreshed at 6c673c32fa0c636a110600bbd9a2e112e86d5bea. The isolated worktree starts there. Older files were read directly from the pinned Git objects in [Sources.json](../111-synthesis/Sources.json). To reproduce the source identity check from the repository root after fetching those commits, run

~~~text
git rev-parse 3c293b9f7710ee01f42ce5e93659e3fe4d2c6242:RamseyRelative/Parallel/103-incidence/Pairs.md 1b27b1d5e1ced88a07cbbd53766802ee28a90a96:RamseyRelative/Parallel/99-support/README.md
fbe34dc93dc21ce0ea952bbd891c92e62f0cc92c
cf025bde70c58a2dbf3e303990abc51b04932baf
~~~

[P]: https://github.com/Drefetr/open-math-agents/blob/3c293b9f7710ee01f42ce5e93659e3fe4d2c6242/RamseyRelative/Parallel/103-incidence/Pairs.md
[M]: https://github.com/Drefetr/open-math-agents/blob/3c293b9f7710ee01f42ce5e93659e3fe4d2c6242/RamseyRelative/Parallel/103-incidence/Matching.md
[S]: https://github.com/Drefetr/open-math-agents/blob/1b27b1d5e1ced88a07cbbd53766802ee28a90a96/RamseyRelative/Parallel/99-support/README.md
