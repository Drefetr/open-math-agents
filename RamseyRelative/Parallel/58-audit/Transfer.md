# Transfer and audit of Eight

I find no unsupported implication in [Eight](../48-synthesis/Eight.md). The multiplicity variant below is needed for the [cube theorem](README.md). Taking every multiplicity one gives the original construction. In this note $h$ is the **edit budget**, $1\le h<r$. The total order off the classes is denoted by $H_0$. These quantities play different roles.

Fix the graph $J$, $S,\mathcal A,\mathcal B$, homes and multiplicities of README §1, requiring only its structural hypotheses and that $T$ hits $\mathcal A$ for §§1–4. Fix three independent roots. We can use identical links, disjoint links or any compatible overlaps. More generally prescribe triangle-free links without isolates, each with an inconsistent spoke formula. Shared signs must agree, each link must be induced on its support in the union, and the union must be $K_4$-free with all triangles split. Use the stated double pentagons for the full ten-clause conclusion.

## 1. Forcing and one private layer

**Core.** An edge signed $i$ forbids giving both endpoint spokes sign $i$. On the two five-cycles meeting just at the hub, starting the hub spoke at 0 forces alternation on $01010$ and fails at closure. Starting at 1 fails on $10101$. There are five clauses per sign. Removing any edge leaves an intact cycle and a path attached at the hub. Alternate spokes along the four forward edges of the intact cycle, starting opposite its closing colour. Properly two-colour the path from the fixed hub. This checks every removal.

Use the positive and negative signal senders at endpoint distance at least four of [Forced §1](../../DegreeThree/Forced.md). The input is a $K_4$-free graph admitting a signing splitting its triangles and forcing equality or inequality of two signal edges in every such signing. Both allowed assignments extend by global inversion. For the existence proof see also [46 Inputs §1](https://github.com/Drefetr/open-math-agents/blob/5eaed5a29bcbd59027fc564301c6385ff4f6aa61/RamseyRelative/Parallel/46-referee/Inputs.md), including the finite line argument. In that construction the power embeds both fibres induced because at least one coordinate varies. The homogeneous copy forces the two unrolled alternating walks to conflict on the identified spoke. Just before the first failed identification the adjacent signals must differ, and chaining along paths of lengths six and seven gives the required distance and parity.

Use **one reference edge**. For each distinct prescribed edge attach $h$ separate senders requiring its sign relative to the reference. All interiors are fresh. Attach each root to precisely its own support in this core. A clique involving a private vertex stays in one sender since it cannot contact both signals, and there are no edges between interiors. Root links are triangle-free. Drop forcing edges in no triangle. This cannot affect signability, since a signing of what remains extends over these edges arbitrarily. Signal edges cannot be dropped, since within a sender a freely flippable signal contradicts its forced relation. Every spoke lies in a triangle by absence of isolates. Write $Q$ for the resulting core of order $q$ with $\ell$ triangles, and $M$ for its nonroots.

The prescribed signing extends on $M$ and every good signing there realizes all required signs up to simultaneous inversion. Within **each** sender, flipping the prescribed edge alone must produce a monochromatic triangle. The third point lies in that sender's interior by separation. Hence every link edge has $h$ distinct centres in $M$ whose two legs are opposite to the edge. This proof works even when other union edges give extra triangles. Already $M$ with any one root is noncolourable by the spoke formula.

**Selector.** Repeat the following private construction $r$ times, sharing $Q$ and with no edges between private layers. Write $Y$ for one layer. Give each $v\in Q$ a marker $p_v$ adjacent to it. Form a full binary tree on $\ell$ leaves, each leaf adjacent to the three markers of its designated core triangle. Each internal node contributes an edge, its two ends seeing all leaves in the respective child subtrees. Call the graph of these private points $B$. These incidences are bare. With $j>0$ leaves selected, exactly $j-1$ branching nodes lose both ends, by the binary tree on those leaves after suppressing unary nodes. At least one core-marker pair is empty since a chosen leaf excludes three markers and safety forbids their triangle. Thus a safe set in $B\cup Q$ has size at most $q+\ell-1$, also immediate with no leaf. For each triangle $A$, take its leaf, one compatible end per internal edge and all markers outside it. The resulting $D_A$ has size $q+\ell-3$ and $D_A\cup A$ induces just the edges of $A$.

**Patterns.** Use ordered coordinates $O$, one per selector point except that all three root markers form one last coordinate. At each coordinate $t$ combine its part with $b_0$ new independent extras to make the independent group $G_t$, where $b_0>|B|+12q+10$. Put $c_0=b_0|O|+q+\ell-1$. For each proper $P\subsetneq O$ create an independent $Z_P$ of size
$$
 c_0-b_0|P|-\alpha(B_P)
$$
where $B_P$ is the selector induced on the parts in $P$. Assign one point to each core vertex and split the surplus as evenly as possible among the roots. There are more than $3q$ surplus points per root even allowing integer rounding. Each point assigned to $v$ sees $v$ and the group at the first omitted coordinate, except for $p_v$ if present. Distinct pattern sets have no edges between them.

At each coordinate install a complete bipartite switch with shores labelled 0 and 1 each of size $l$ larger than the total nonswitch order in $Q\cup Y$. Each group sees shore 0 at its coordinate. Each point of $Z_P$ sees the shore opposite the membership bit at every coordinate. There are no other contacts. At the first omission these two shore lists are disjoint. The individual marker exception prevents a triangle at $v$, and the grouped root markers are independent. Consequently all added edges are bare.

**Cap and covers.** Put $K_0=l|O|+c_0$. An empty switch gives strict slack. Otherwise the occupied shores of a safe set define $P$. Only groups in $P$ can contribute. At the full pattern all $Z$ sets are excluded, so use the selector bound and extras. At a proper pattern just $Z_P$ can occur. The groups contribute at most $b_0|P|+\alpha(B_P)$, and matching each core vertex to one assigned point bounds the combined contribution of core and pattern set by $|Z_P|$. Thus $Q\cup Y$ has safe cap at most $K_0$.

For every $y\in Y$ fix a host-independent $K_0$-set $B(y)$ inside $Y$ through it containing a neighbour of **every** core vertex. Use full prescribed shores. At the full pattern take all extras, all markers and one end per internal pair. At proper $P$ take allowed extras, a maximum of $B_P$ and all of $Z_P$. In the first case the markers give coverage, in the second the assigned points do. These choices cover all private points by using full, empty and singleton patterns and each $Z_P$'s own pattern. The grouped part can be taken in full at its singleton. No point belongs to two layers and no two private covers from different layers conflict.

**Response.** On one terminal side allow arbitrary changes inside $M$ preserving every prescribed edge's side status. Keep $Y$ and its contacts to $M$ intact. Against any independent row restricted to $M\cup Y$, choose the opposite shore to any touched shore, and at untouched switches choose 1 precisely when the group is missed. A touched 0 excludes the group. Thus all chosen shores and allowed groups miss the row.

At any root $a$ there is an opposite link edge $xy$ with neither end in the row. Otherwise the link contacts in the row cover all opposite edges and are independent on present edges. Giving these contacts the side sign and all others the other sign solves the formula. At the full pattern take the selected shores, extras, $D_{axy}$ and $x,y$. This gives a disjoint independent $K_0$-set with only one used core pair, the opposite edge.

For proper $P$ begin with the private cover for that pattern. Only $Z_P$ can conflict. A touched switch excludes all of it, since it sees the shore opposite the chosen bit. Otherwise the first omitted group was hit. A conflict with a point assigned to $v$ forces the row's intersection with that group to be **exactly** $\{p_v\}$, including when the group is the last part.

* For a nonroot there is just one assigned point in this $Z_P$ at $v$. Replace it by $v$, absent from the row by its assigned incidence. Its marker is omitted, no other selected point sees it and no other core point is used.
* For a root $v$ several assigned points may conflict. The first omitted coordinate is last, no switch was touched, all earlier groups were missed, and the row misses the extras and the two other root markers there. Change to the **full** response at precisely $v$. It omits $p_v$ and uses no pattern point. This resolves all these conflicts at once.

Finally for a present prescribed edge $xy$ and one of its opposite centres $z$, take the full shores of bit 1, all extras, $D_{xyz}$ and $x,y,z$. This is a $(K_0+1)$-set with sole original side edge $xy$. It is used after erasure only when neither leg was inserted.

## 2. The host, cap and actual execution

Take an independent $W$ with $h$ markers per core point, each seeing just its assigned point so far. Write $w=hq$ and $H_0=q+w+\sum_Y |Y|$. Use independent classes $U_j$ of sizes
$$
 |U_0|=m-w-1,\qquad |U_j|=m-a_j K_0\quad(j\ne0)
$$
and join completely along $J$. All classes indexed by $S$ see all of $W$. For each $u\in U_j$ and **each layer** with home $i$ adjacent to $j$, prescribe one private cover $B(y)$ in that layer as its neighbourhood there. Repeat every tuple of choices in $U_j$ at least $H_0+2r+10$ times. Choose $m>H_0+2r+10$ sufficiently large to permit these repetitions, including the empty tuple, and fill any surplus by repetition. There are no further edges.

The outer contacts remain bare. Two adjacent classes cannot see the same layer since both would neighbour its home, and cannot both see $W$. Each class point sees independent prescriptions in disjoint layers, no core point and no conflicting pair via $W$. No outer triangle has been added. In particular the host remains $K_4$-free, with exactly the prescribed marked neighbours at each root, and its signing obstruction survives.

A safe selection of size at least $C-2=rm-2$ must represent exactly $r$ classes on a support $t$. Fewer give at most $(r-1)m+H_0$. At most $H_0+2$ points of any represented class are omitted. If $i\notin t$ has layers, a represented neighbour exists by maximality, and repetition bars every point of those layers. Let $b_t$ count actual omissions in all represented classes.

* If $0\in t$, all layers are barred. Matching the core to different markers in $W$ gives total at most $C-1-b_t$.
* Otherwise $t$ meets $T$, hence $W$ is barred. The represented classes give $C-b_t-K_0\sum_{i\in t}a_i$. Sum the layer bounds over precisely these $\sum_{i\in t}a_i\ge1$ layers. The shared core is counted at least once, giving total at most $C-b_t$.

Equality occurs on every $t\in\mathcal A$ by taking the full classes and one private cover per represented layer, an independent choice already in the host. Thus the safe cap is exactly $C$. Each terminal side keeps all bare edges and one sign, so is triangle-free and every independent set there is ambient-safe.

**Execution check.** Use the program in [Trace19, route_suffix](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean), since the predicate `Route` alone omits the failed trial test. Minimize a bad marked subgraph by edges inside $M$ with a surviving root. Its support contains that root since $M$ is colourable. It is also an ambient witness with support in the current labels, so every surviving root is live, even for identical links. No outside point can be live, as it has no incident marked edge.

Write $M'$ for marked degree into the live set and $B'$ for bare degree into the current remainder. From [Baseline](../../../Cap18Research/Lean134/sources/Baseline.lean) and [AdaptiveCap](../../../Cap18Research/Lean134/sources/AdaptiveCap.lean), payment is $2M'+4B'$, shortfall is $2(C-8-B')-(M'-8)$ and adaptive score is $2(C-8-B')-3(M'-8)$. The two maximizations are therefore $2M'+4B'$ and $3M'+2B'$. On the core $M'\le q-1$. All core points have the same bare contributions from $W$, markers and base assignments, none from classes, and no bare edge within the core. A surviving root has more than $3(q-1)$ additional bare contacts over any nonroot by the surplus assignment. These contacts persist through every prefix.

Both choices strictly prefer roots, with arbitrary ties among them. With three and then two roots the first trial fails by another root's witness. It consumes **no deletion**. The adaptive minimization runs in the same set, deletes a root and leaves a bad witness. At the last root the first trial succeeds since $M$ is colourable. This gives two nonterminal steps and one stop. The live witness supplies the size and energy floors for any admissible witness bounds as in `trace_floor`. These are paper checks of the actual choices.

## 3. Exact test, free pair and star

For a final old graph $K$, site graph $L$ and rows $A_i$ in the old labels, require $K,L$ triangle-free, rows independent in $K$, and adjacent sites to have disjoint rows. This checks all four triangle types. The exact remaining requirement is
$$
 |I|+\alpha\left(K-\bigcup_{i\in I}A_i\right)\le C
 \quad\text{for every independent } I\subseteq V(L).
$$
Fix the selected sites and maximize the old part. This includes $I=\varnothing$, all nonextendible traces, and a common $K$ for all rows. No intermediate cap test occurs.

Each independent $C$-set on an unedited side uses every point of its represented classes and some class in $S$. Take two disjoint rows each having one point from every $S$ class and join their sites. They are independent top hits, so the pair succeeds on every side.

Keep this pair. Choose a fresh representative in every class on $\{0\}\cup S$. Erase the $r$ bare star edges among them. Give a third site precisely these $r+1$ contacts, with no new edge to either retained site. Triangle-freeness follows immediately. At most two sites can occur in an independent selection.

* If its old part uses both ends of any erasure, set aside all representatives. The chosen leaf excludes the rest of $U_0$ and the chosen centre excludes the rest of every $S$ class. Remaining class indices are independent and can be augmented by 0. The total is at most $(r-1)m+H_0+(r+1)+2<C$.
* Otherwise the old part was independent before changes. Below $C-2$ it suffices even with two sites. At or above that size use §2. On $\mathcal A$ each selected site forces a distinct class omission by disjointness of the three rows and intersection with $S$. On $\mathcal B$ the unit of slack pays for at most one retained site, and the third site forces omission at 0.

This covers the old rank alone and all applicable new parts, without extending any trace. The same choices, including the old erasures, work uniformly over routes, signs and signings.

## 4. Protections and row projection for arbitrary multiplicities

Fix any good signing and either side. Let $K$ be the final old graph with at most $h$ changed pairs. Assume triangle-freeness and $\alpha(K)\le C$ as required. A nonedge with $h$ distinct common neighbours cannot be inserted. Its $h$ two-edge paths are edge-disjoint, so even this one insertion would require $h$ erasures besides itself. We never add this bound across proposed insertions.

Here is the accounting for all old types. The old parts are the classes, private layers, $W$ and $M$.

| Pairs | Reason or use |
|---|---|
| Class to class | Within one class or across nonadjacent indices a common adjacent class protects the pair. Across adjacent indices row independence charges erasures. |
| Class to layer with home $i$ | If the class index equals $i$ or is nonadjacent to it, use a common adjacent class with repeated prescriptions through the private point. At adjacent indices erased contacts enter the projection. Insertions there cannot spoil a class-and-layer selection on one independent support. |
| Different layers | Simultaneous tuples in $U_0$ protect the pair, even at a repeated home. |
| Inside one layer, or layer to $M$ | A toggle puts its home in $D_1$. In the projection itself even a damaged cover works if all its edges to a common class point survive. |
| Class to $M$ | At $S$ the $h$ markers of the core point in $W$ protect. Other insertions put the class index in $Z$. There were no such edges originally. |
| $M$ to $M$ | Opposite link pairs are protected by the $h$ private centres. Erasure of a present one is handled separately. Other pairs are unused except the two legs in its witness, where the centre is chosen after edits. |
| Inside $W$, or $W$ to class | Use common $S$ classes within $W$ and with any class on a support through 0, by diameter two or directly at 0. At $S$ a row using $W$ must pay erasures. |
| $W$ to a layer or to $M$ | No constructed old top, near or violation after edits uses both parts of such a pair. They may change freely within the common budget. |

In particular a support $t\in\mathcal A$ having exactly one layer, avoiding $D_1\cup Z$, can be combined with an intact response or a surviving link witness there. Its classes contribute $C-K_0$ points and the other part $K_0$ or $K_0+1$. For the witness, once $xy$ is erased at most $h-1$ insertions remain. Each could spoil only one of the $h$ distinct choices of centre by inserting a leg. All other possible insertions are excluded by the table and the choice of $t$.

**Projection.** For any independent row hitting all independent $C$-sets of $K$ let $R$ be its represented class indices. Start $X=R$. For each $i\in T\setminus R$ add $i$ exactly if for every $j\in R\cap N(i)$ some incidence from $U_j$ to **some** layer at $i$ was erased. An empty neighbour list satisfies this condition, so the index is added. Each edge within $R$ costs a class erasure. Each further induced edge costs a class-to-layer erasure by this rule, as added indices are mutually nonadjacent. Each such erased pair identifies just one unordered index pair. Thus also the **union** of induced edge sets over any number of rows costs at most $h$.

If some $t\in\mathcal A$ misses $X$, take all classes of $t$. For each $i\in T\cap t$ the negated rule provides one represented neighbour $j$ with **no** erased incidence to any layer at $i$. Choose a row point of $U_j$. Its prescribed covers at $i$ remain in its $K$-neighbourhood, so they miss the row and remain independent by triangle-freeness. Cross-layer and class protections apply throughout. Their union with the selected classes gives a missed independent $C$-set. Thus $X$ is eligible.

## 5. Variable budgets with one layer per $S$ index

Return to $a_i=1$ on $S$. Let $\mathcal P$ be the members of $\mathcal A$ meeting $S$ once. Write $E(X)=E(J[X])$, $e(X)=|E(X)|$, $x=X\setminus S$. For $D\supseteq x$ set
$$
 L(D)=\{i\in S:\ \forall t\in\mathcal P,\ i\in t\Rightarrow t\cap D\ne\varnothing\},
 \qquad
 c(D,X)=e(X)+|D|-|x|+
 \sum_{j\in D\setminus(S\cup x)} |N(j)\cap(S\setminus D)|.
$$

**Transfer theorem.** It suffices that

1. $|x|\le e(X)$ for all eligible $X$,
2. for any eligible $X,Y$ with $|E(X)\cup E(Y)|\le h$, including equality of the rows, some $t\in\mathcal B$ misses $X\cup Y$,
3. $c(D,X)+r-|L(D)|>h$ for every eligible $X$ and $x\subseteq D$ with $|D|\le h$.

The original $|L|\le c$ implies condition 3 and is equivalent to it at $h=r-1$. The conclusion is the same pair and $h<\mathrm{price}\le r$ with the quantifiers of the README. In particular at $h=r-1$ the price is exact.

**Disjoint charges.** Take a projected $X$ or the auxiliary $X=S$ (eligible by maximality, with no induced edges). Put $D=x\cup D_1\cup Z$. Each of $D_1$ and $Z$ needs one edit per index in disjoint pair types, separate from the $e(X)$ erasures. Thus $|D|\le h$ by condition 1. We charge $e(X)$, then $|D|-|x|$ for the damage indices outside $x$.

For each $j\in D\setminus(S\cup x)$ choose **one** insertion $uv$ from $U_j$ to $M$. For every $i\in N(j)\cap(S\setminus D)$ its prescribed cover contains a neighbour $p$ of $v$ in layer $i$. The edge $pv$ survives since $i\notin D_1$. Triangle-freeness forces erasure of $up$. These charges are distinct by the ordered class index and layer index $(j,i)$. Several insertions at the same $j$ may share such an erasure, so **no further charge at that $j,i$ is made**. Different $j$ require different class endpoints. The charges are outside $E(X)$ because $j\notin X$, and are neither layer-internal, layer-to-core nor class-to-core edits. Thus at least $c(D,X)$ charges are established, all away from $W$ and away from pairs internal to $M$.

**Present links first.** Apply this count with $X=S$ before using a response. An erased present link edge costs a separate edit internal to $M$, so $c(D,S)\le h-1$. Condition 3 gives $r-|L(D)|\ge2$. A single surviving index suffices for a support in $\mathcal P$ avoiding $D$. Section 4 now gives the independent $(C+1)$-set, a contradiction. This step needs coverage even if no candidate row has yet been fixed.

**Exclude $W$.** For each $i\in S\setminus R$, necessarily $i\in L(D)$. Otherwise a support in $\mathcal P$ at $i$ avoiding $D$ misses $R$ since it avoids $x$ and has no other $S$ index. Use the response, now valid since all link statuses have survived. Section 4 supplies a missed $C$-set. Hence $|R\cap S|\ge r-|L(D)|$. A row touching $W$ costs at least this many **additional** erasures to $W$, contradicting condition 3.

For any two rows, condition 2 applies on the common $K$ by the projection charge. The full classes on the missed support with $W$ are independent by §4 and have size $C-1$. This forces adjacency and excludes a triple. The proof allows repetitions even when the resulting required adjacency would itself be illegal. Section 3 supplies the upper witness.

**Optional extension.** Condition 1 was used only to bound $|D|$. It can be omitted if condition 3 is instead checked for every $D\supseteq x$ with $|D|-|x|\le h-e(X)$, regardless of $|D|$. The same proof applies since the edits accounting for $D\setminus x$ are separate from the projection charges. The verifier here implements the question's domain $|D|\le h$. No inference from that domain alone is made after a failure of condition 1.

For the original example at budget seven, the prescribed seven senders and markers suffice. The smaller numerical slack $m>H_0+20$ and repetition $H_0+20$ in Eight already exceed the losses $H_0+2$ and $H_0+9+2$ used above. The proof with arbitrary fixed positive root count also works on replacing $12q$ in the surplus choice by $4dq$ for $d$ roots and using $d-1$ nonterminal steps. The unbounded family needs only $d=3$.
