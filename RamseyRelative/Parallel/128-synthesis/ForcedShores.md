# Forced shores and alternative openings

**Result.** An obstruction to a common forcing row has a short description in terms of shores, but need not obstruct repair of the actual maxima. If $m$ new sites are certified by returns on $p$ old labels containing a marked endpoint, then in a first failure the minimum number of exterior vertices hitting all contradictory supports is at least $m-p+1$. The proof installs all sites in one output. Two complementary rows give a graph version in §4, including a restriction on every marked vertex with no bare neighbour.

A family of connected fully sharp graphs in §§6–7 exhibits arbitrarily long implication chains, failure at **every** single pivot, and an explicit alternative opening on the same chain. A different arrangement defeats openings on arbitrarily many prescribed sites. Both arrangements have a paid separator. The general dichotomy remains open.

This continues [Coupled separators](CoupledSeparators.md) and [arbitrary openings](ArbitraryOpenings.md). All claims are symbolic paper arguments except the explicitly checked finite module. No bound on the number of demands or the size of a forced component is used.

## 1. The forcing system and its scope

Use a finite simple $K_4$-free graph $H$, for example the actual remainder after an opening, with witnesses recomputed there. A safe set contains no bare edge and no triangle. For $U\subseteq V(H)$ seek one independent row $I$ containing every bare neighbour of each $q\in U$ and meeting every edge of every link $H[N_H(q)]$. Repeated contacts refer to the same variable.

Write $D$ for the required vertices, $F$ for the union of required edges, and $x_a$ for membership in $I$. Require
$$
 x_a\ (a\in D),\quad x_a\lor x_b\ (ab\in F),\quad
 \neg x_a\lor\neg x_b\ (ab\in E(H)).
$$
Thus every required edge has exactly one chosen end. In each nontrivial connected component of $F$, an odd cycle is impossible and otherwise one Boolean chooses a whole shore. Substitute these literals in all remaining clauses. A vertex outside the components can be set to its required value if in $D$, and to false otherwise. An ambient edge within one shore can itself forbid that shore.

After substitution a constant contradiction or incompatible units suffice. In general replace each clause $l\lor r$ by the implications $\neg l\to r$ and $\neg r\to l$, duplicating a literal for a unit. The obstruction is mutual reachability of a literal and its opposite. Necessity follows by propagation. For sufficiency order the strongly connected components topologically and choose the later of each complementary pair. A violated implication and its contrapositive would contradict that order. A certificate on original vertices includes the required-edge paths that justify all parity substitutions. This works also with several rows, using distinct variables for distinct rows and negative binary clauses for forbidden simultaneous choices.

**Scope correction.** In §6 of the preceding note the row forces every missed maximum to contain $U$, by adding any missing $q$. But an unsafe $U$ cannot give a satisfiable system in the first place. A bare pair requires both ends, and a triangle requires an independent vertex cover of that triangle. In fact every forbidden set meeting $U$ meets $I$. Consequently if $I\cap U=\varnothing$, every safe selection off $I\cup U$ can take all of $U$. If $q\in U\cap I$, it must be isolated, since any incident forbidden set would require another selected neighbour. This also explains why a contradiction in this system alone says nothing about whether a top-hitting row exists.

## 2. Direct use of a certificate support

Now let $G$ be a minimum-marked first failure at cap $C$, order $M(C)+1$, and $\Delta_d=M(C)-M(C-d)$ as in [the separator theorem](ArbitraryOpenings.md#1-how-much-each-piece-has-to-cost). Take an arbitrary old set $P$, $R=G-P$, and a nonempty **ambient-safe** return $U\subseteq P$. Write $u=|U|$. Define on $R$:

* $D_U$ consists of the outside endpoints of original bare edges from $U$, together with the outside tips of original triangles having two vertices in $U$.
* $F_U$ consists of the outside edges of original triangles having one vertex in $U$.

Only forbidden sets contained in $U\cup V(R)$ enter. Here the witnesses for the return are evaluated in $G$; the output remainder uses its own intrinsic marks. In particular one must not impose a new unit just because an old marked edge became bare after deleting another site.

For any $Y\subseteq V(R)$ containing $D_U$ and covering $F_U$, every intrinsic safe selection of $R-Y$ can take all of $U$ in $G$. This gives the unconditional price
$$
 \boxed{|P|+|D_U|+\tau(F_U-D_U)\ge 1+\Delta_u,}                 \tag{1}
$$
where $\tau$ is ordinary vertex cover. Independence of the deleted cover is unnecessary. A certificate support $S$ may be used directly by taking $Y=S\cup D_U$ and completing it by a cover of the residual required edges. This accounts for all demands off the displayed paths.

## 3. Paying for contradictory supports with additional sites

Fix a triangle-free graph $K$ on $m$ new sites. Assume $P$ contains a marked endpoint. For each nonempty independent site choice $A$ specify a safe $U_A\subseteq P$ of size at least $|A|$. Different choices may use different returns, including overlapping returns. For each unit or edge requirement of $U_A$ in §2 choose one site of $A$ to meet that requirement. These assignments are fixed simultaneously, not chosen after seeing the rows. A unit needs one contact. An edge needs one of its two contacts in the designated row. Require independent rows and disjoint rows across site edges. This is a single system of §1 on copies of $R$. Fixing a designated site is sufficient. Searching all designations is equivalent to demanding coverage by the union of the selected rows for these particular returns.

For an exterior deletion $X$ omit all clauses using a deleted variable, deleting **all copies** of each point in $X$. In particular an edge requirement incident to $X$ disappears rather than becoming a unit. This is valid because its triangle can no longer be selected. Surviving requirements are still the original ones in $G$.

A contradictory support is a set of exterior labels on which the restricted clause system is inconsistent. Equivalently take the labels in a full contradiction certificate from §1, including the paths justifying contraction. The minimum size $t$ of a set meeting every such support is precisely the minimum deletion making the system satisfiable: any residual contradiction would have an untouched certificate, and an untouched certificate remains a contradiction. This equivalence concerns the fixed clauses, without recomputing them from a different graph.

**Support price theorem.**
$$
 \boxed{t\ge m-|P|+1.}                                          \tag{2}
$$
Indeed otherwise choose $X$ of size at most $m-|P|$ and use the satisfying rows on $R-X$. Install $K$ and the rows. All new edges are bare, so there is no new triangle or activated witness in the remainder. For any safe output selection the selected sites form an independent $A$. Its exterior part is safe in $G$ and misses the selected rows. If $A$ is nonempty it can take all of $U_A$ by the unit and edge requirements. Thus the output has cap at most $C$. Its order is at least the original order, and a mark incident to $P$ has been lost. Restricting any excess order preserves the contradiction to minimality.

In particular a maximal collection of certificates on pairwise disjoint exterior supports has union of size at least $m-|P|+1$, since the union meets every certificate. More usefully, any proposed deletion set, including the support of one certificate, can be tested by solving the residual 2-SAT instance. No bound on path lengths is needed.

## 4. A graph criterion for replacing a whole set twice

Take $P=U$ safe, touching a mark, and install $K_{u,u}$. Use one common row per side, with return $U$ on either side. This is legitimate because only one side can be selected. The two rows must be disjoint. Hence every unit must be deleted and each remaining required edge must have one endpoint in each row.

For $X\supseteq D_U$ let $W_X$ be the nonisolated vertices of $F_U-X$. The two rows exist exactly when $G[W_X]$ is bipartite. Every endpoint must occur in one row, and **all** edges between endpoints must cross. Conversely a bipartition supplies the rows. Deleting a vertex may make other endpoints isolated, which is why the endpoints are recomputed. Thus
$$
 \boxed{\min\{|X|:D_U\subseteq X,\ G[W_X]\text{ bipartite}\}\ge u+1.}       \tag{3}
$$
This differs from testing bipartiteness of the required edges alone. Equivalently one must hit the units and all odd cycles on remaining endpoints, allowing an endpoint to drop out when its last required edge disappears. For a static certificate attach one incident required edge to every vertex of an odd cycle of the ambient endpoint graph. Hitting all these enlarged supports is exact.

For a concrete alternative opening, start at $X=D_U$. While an odd cycle remains, put its vertices into $X$ and recompute. If the final $|X|\le u$, install the two sides as above. If the final bipartition has shores $L,R'$, then $X$ together with either shore is a return cover, so even when the opening is too costly,
$$
 u+|X|+\min(|L|,|R'|)\ge 1+\Delta_u                              \tag{4}
$$
is necessary. One can flip the components independently to optimize this price. Neither test licenses ignoring a second obstruction disjoint from the first.

**Consequences.** If a marked $q$ has no bare neighbours, then deleting **any single vertex** from its link must leave an odd cycle. Otherwise $U=\{q\}$ and the one deletion pay for two adjacent sites. More generally, suppose a marked site set $P$ has been opened and $H=G-P$. Take $u$ vertices $U$ in $H$ safe in $G$. If the two-row test using the ambient requirements on $U$ outside $P\cup U$ succeeds after $d$ further exterior deletions, then $|P|+d\ge u+1$ whenever $P\cup U$ touches a mark. Indeed use $P\cup U$ as the old set in (2) with $2u$ sites. If $U$ is safe in $H$, its stronger intrinsic requirements there also suffice. In particular many compatible forced components can pay for the pivot set jointly.

For two different nonempty safe returns $U,V\subseteq P$ use $K_{|U|,|V|}$ instead. The two systems only interact through disjointness. Their contradictory supports must have transversal number at least
$$
 |U\cap V|-|P-(U\cup V)|+1.
$$
This gives an alternative even when repeating one side is too expensive. The price comes from reuse across mutually exclusive choices.

## 5. Alternative openings from simultaneous losses

Open $P$ touching a mark and partition $H=G-P$ into blocks $V_i$. Edges between blocks are allowed. Let $a_i$ be the largest size of a subset of $V_i$ safe in **$H$**, retaining witnesses throughout $H$. Assume $h=C-\sum_i a_i\ge0$.

Choose disjoint groups $Q$ of block indices. In the union of each group find two disjoint independent rows $I_Q^0,I_Q^1$. Suppose every selection in the group safe in $H$ and avoiding $I_Q^b$ has size at most
$$
 \sum_{i\in Q} a_i-d_Q^b
$$
for nonnegative integers $d_Q^b$. Then a first failure requires
$$
 \boxed{M(h)+\sum_Q(d_Q^0+d_Q^1)<|P|.}                       \tag{5}
$$

Indeed install a complete bipartite graph with side sizes $d_Q^0,d_Q^1$ for each group. Every site on side $b$ contacts precisely $I_Q^b$. There are no edges between gadgets. Independence and disjointness ensure all new edges are bare. A safe choice using a gadget selects at most one side and loses at least that many vertices in its group. Losses add on disjoint groups even with edges between groups. Ungrouped blocks respect their own bounds. A disjoint triangle-free graph of order $M(h)$ and independence number at most $h$ spends the slack. Thus failure of (5) gives descent as in (2).

For instance, pair blocks along any matching where each matched pair has a unique crossing edge $ab$, bare in $H$. At each end find two disjoint local independent rows avoiding that end, each forcing every missed local maximum to contain the end. Unite rows of equal index across the pair. They are independent since they omit the bridge endpoints. Missing either union row costs at least one in the pair, since two full blocks would select $ab$. Thus each matched pair pays for two sites. This argument uses the actual maxima, so it still applies when the link clauses fail.

**Overlapping regions.** In fact allow arbitrary regions $B_j\subseteq V(H)$ with weights $w_j\ge0$ covering every vertex to total weight at least one. Let $c_j$ be the maximum size in $B_j$ safe in $H$. Use any triangle-free site graph on $m$ sites with fixed independent rows disjoint across edges. For each independent site choice $A$, including the empty choice, let $l_j(A)$ be the drop in $c_j$ on forbidding the union of the chosen rows, keeping witnesses fixed in $H$.

A first failure requires, whenever $m\ge |P|$, some independent $A$ with
$$
 \sum_j w_j l_j(A)\le \sum_j w_j c_j-C+|A|-1.                 \tag{6}
$$
Indeed the installed graph must admit a safe set of size at least $C+1$. Its exterior part has at least $C+1-|A|$ vertices. Counting those vertices with covering weights proves (6). The **same** $A$ works for every cover and every choice of regions for these installed rows. Thus witnesses against individual $A$ may use different covers. Each cover may charge overlapping losses only after paying the corresponding weighted upper bounds. This avoids assuming that local optimizing selections occur together.

For example take a region for each group of a possibly overlapping family and give it weight $w_j$. Suppose $\sum w_j c_j<C+1$ and gadget $j$ has the two rows of (5) with losses measured against $c_j$. Give its sides sizes $\lfloor w_j d_j^b\rfloor$. With no edges between gadgets, monotonicity makes the weighted loss at least $|A|$ for every choice. Thus the total number of sites must be less than $|P|$. Including additional regions with no sites is allowed. The unit-weight disjoint construction of (5) also spends unused integral slack.

## 6. A connected family resistant to every single opening

Use the icosahedral graph $J$ with the labelling in [the finite check](forced_shores.py). Its twelve vertices have pentagonal links, each edge has two witnesses, and it is $K_4$-free. The following finite facts suffice.

* There are 112 safe six-sets and no safe seven-set. Each triangle occurs as the unique triangle on some seven-set.
* For every independent $I$ and every vertex $p$ there is a safe six-set avoiding $I\cup\{p\}$. It suffices to check the 26 maximal independent sets against all twelve vertices.
* In $J-1$ the following two disjoint independent rows both omit the indicated vertex $a$ and each forces $a$ into every missed six-set.

| $a$ | first row | second row |
|---|---|---|
| 0 | 2, 5 | 8, 6 |
| 5 | 0, 2 | 8, 6 |
| 8 | 0, 6 | 2, 5 |

Deleting one vertex leaves a witness for every surviving internal edge. Thus the six-sets in the last test are exactly the original tops avoiding 1. In particular the row $\{0,2\}$ forces 5 although it misses the edge $\{4,6\}$ of its link. Run the linked standard-library script with assertions enabled to reproduce these exhaustive local checks.

Join $N\ge2$ copies of $J$ along any tree by one bare bridge per tree edge, using arbitrary ports, possibly reused. There are no crossing triangles. The cap is $C'=6N$. Root the tree anywhere, take a top in the root and in each other copy take a top omitting the port toward its parent. The individual upper bounds give equality. Rooting at any specified triangle and using its seven-set instead proves full triangle sharpness, with a bare-free set of size $C'+1$ containing that triangle alone.

Every vertex is marked. Open any one vertex $p$ and consider **any** independent row on the remainder. Root at its copy. Avoid the local row and $p$ there, and avoid the local row and the parent port in each other copy. The union is still safe after opening and has size $C'$. Hence no single bare opening works.

Even arbitrary numbers of prescribed openings may fail together. Use a star with all central bridges at the same vertex $z$. Open at most one point per leaf and none in the centre, with at least one opening. For any one new site's independent row avoid that row and $z$ in the centre, and the row and the opened point (or a dummy point) in each leaf. Again a full safe set survives. Taking that site alone exceeds the cap regardless of the triangle-free graph on the sites.

**Separator check.** Delete a leaf copy and the parent port for cost 13. Any safe six-set of that leaf returns. Two disjoint pentagons and two disjoint edges give a triangle-free graph of order 14 and independence number six, so $M(C')-M(C'-6)\ge14$ by disjoint union. This entire family is excluded from first failure. The example tests a limitation of the row argument even under sharpness.

## 7. Implication paths of unrestricted length

Use a path of copies numbered $0,\ldots,m+1$ for any $m\ge1$. Write $a_i$ here for vertex $a$ in copy $i$. The bridges are
$$
 0_0\,5_1,\qquad 5_i\,8_{i+1}\ (1\le i<m),\qquad 8_m\,0_{m+1}.
$$
Open vertex 1 in every copy. In the remainder ask for one common row satisfying §1 for all vertices labelled 0. Their internal links are the paths $8,7,11,5$. The two end copies also impose bare-neighbour units. In a middle copy let $X_i$ mean selection of 5, so selection of 8 means $\neg X_i$. The constraints on these choices are exactly
$$
 X_1,\qquad X_i\to X_{i+1}\ (1\le i<m),\qquad \neg X_m.
$$
Indeed choose either shore in the end copies and leave all unrequired vertices outside the links unselected. The internal paths are induced and the listed bridges account for every crossing constraint. The system fails. Removing either unit permits a constant choice, and dropping any one internal bridge prohibition permits a true prefix and a false suffix. Thus every one of these connections is needed for this contradiction.

For even $m$ match the whole path in consecutive pairs. Apply §5 with the table of §6 at the matched ports, local ranks six and no slack. Every pair supplies two sites, **repairing the very same opening**. Unmatched bridges do not affect independence within any one row. For any $m$ a nonempty matching also works if one opens vertex 1 just in the matched copies, leaving all other copies intact. This gives alternative openings along paths of arbitrary length without any assumption that different forcing rows can be combined at one site.

**Remaining barrier.** A first failure must simultaneously have expensive return covers (1), large transversals of contradictory supports (2) for every prescribed design, and insufficient simultaneous losses (5) for every eligible partition and opening. The path shows why a long contradiction alone cannot certify the last condition. I have no argument turning large support transversals into enough losses when the supports overlap heavily or the sum of block ranks exceeds the cap. Neither this example nor the price bounds settle the universal separator-or-repair dichotomy.
