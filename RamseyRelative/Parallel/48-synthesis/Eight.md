# Eight old changes can be necessary and sufficient

## 1. Statement

This synthesis combines the class construction of [41](https://github.com/Drefetr/open-math-agents/tree/736e4dd701197677d71b6e7b4c063487752edb1f/RamseyRelative/Parallel/41-third), the circulant and grouped root markers of [42](https://github.com/Drefetr/open-math-agents/tree/b977a2328d2517c5e5c26a9364b3577724e7eb33/RamseyRelative/Parallel/42-resistance), and the common forcing construction of [44](https://github.com/Drefetr/open-math-agents/tree/83df292fb125e48f99f0a7de09a2853d9714146d/RamseyRelative/Parallel/44-links). The projection lemma, its accounting for multiple insertions, and this application are new here. This is a paper proof with an exhaustively checked finite lemma.

**Theorem.** Fix any positive number $d$ of mutually nonadjacent roots. For each prescribe a finite signed triangle-free link without isolated vertices whose spoke formula is inconsistent. Each sign-$i$ edge forbids giving both endpoints spoke sign $i$. Supports may overlap. Require agreement on shared edges, that the union induces exactly the prescribed graph on each support, and that the signed union is K₄-free with every triangle split. For every sufficiently large integer $m$ there exists a K₄-free graph of exact safe cap $C=8m$ such that

* the graph has no good signing and every adaptive execution deletes exactly these $d$ roots and then stops,
* every good signing of the common terminal labels induces the prescribed links up to simultaneous inversion, with **no other** marked neighbours at a root,
* on **either side of every such signing**, the largest gain with at most seven old unordered pairs changed is exactly two,
* the same adjacent pair works unedited for all these sides. Eight specified bare erasures give gain three, preserving that pair exactly, with a common third row.

Count the final symmetric difference on old labels, including insertions, erasures and mixtures. All new rows and edges can be reselected. There is no intermediate cap test. Larger gains contain a triple by restriction. Thus at $d=3$ the cost to restore the full order on any of these sides is exactly eight. This includes three disjoint copies of the ten clauses of 31 or three **identical** copies, and all compatible mixtures from 44. No claim that eight always suffice is made.

## 2. Finite projection lemma

Use $J$ on the residues modulo 35 with differences $\pm8,\pm12,\pm14,\pm17$. Write $S=N_J(0)$, $E(X)=E(J[X])$, $e(X)=|E(X)|$. The graph has diameter two, is triangle-free, is 8-regular and has independence eight. Call its independent eight-sets supports. Let $\mathcal A$ be the supports avoiding 0, $\mathcal B$ those containing 0, and $\mathcal P$ those in $\mathcal A$ meeting $S$ once. Every member of $\mathcal A$ meets $S$ by maximality. Call $X$ eligible if $e(X)\le7$ and $X$ hits every member of $\mathcal A$. In particular $S$ is eligible.

1. For eligible $X$, put $x=X\setminus S$. Then $|x|\le e(X)$.
2. For eligible $X,X'$ with $|E(X)\cup E(X')|\le7$, some $t\in\mathcal B$ misses both. Repetitions are allowed.
3. For $D$ of size at most seven containing $x$, let $L(D)$ consist of the indices $i\in S$ for which every $t\in\mathcal P$ through $i$ meets $D$. Then
$$
 |L(D)|\le c(D,X):=e(X)+|D|-|x|+
 \sum_{j\in D\setminus(S\cup x)}|N_J(j)\cap(S\setminus D)|.       \tag{1}
$$

**Verification.** [projection35.cpp](projection35.cpp) builds the graph from the positive steps, checks each pair and enumerates independent sets by increasing labels, failing if a ninth point is possible. The three support counts are 2,592, 768 and 750. Each mask with at most seven edges has a unique path through the increasing prefixes of its labels, all within budget. Of 66,884,038 such masks, 4,568 hit $\mathcal A$. The code checks the first assertion directly and finds a common miss for all 176,525 compatible unordered pairs. Of 8,731,848 choices of $D$, just 9,396 have $|L(D)|>|D|$. All others satisfy the inequality by the first assertion. For those 9,396 the code checks 553,122 applicable cases.

[verify35.py](verify35.py) rebuilds by cyclic distance and by levels of independent sets. For the first remaining unhit support it branches on its least chosen available point, forbidding earlier options on that support. On reaching a hit it enumerates all remaining affordable supersets. This partitions all eligible sets without using the first search's decisions. It compares the full [list of decimal masks](Eligible.txt), bit $i$ for index $i$, checks the missed-support implication on all 10,435,596 unordered pairs with repetitions and independently checks (1) by enumerating subsets of $D\setminus S$. For fixed $x$, only the least $e(X)$ is needed. The two [transcripts](Projection.txt) [agree](Verify35.txt). See [replay](projection.sh). There is no negative solver assumption.

## 3. One core and the private layers

Use the positive and negative senders of [Forced §1](../../DegreeThree/Forced.md) at signal distance at least four as in 44 §1. For each distinct edge of the prescribed union require its sign relative to one common reference edge, with **seven** separate senders for that requirement. Interiors are fresh. Attach each root to its support. Drop any edge of the forcing part lying in no triangle. No signal can be lost, since flipping a signal alone would then preserve a good signing of that sender. Separation confines cliques using private vertices to their own senders, and each root link is triangle-free. Call this K₄-free core $Q$, of order $q$ with $\ell$ triangles. Write $M$ for the nonroots of $Q$. The given signing extends on $M$. Every good signing there forces the prescribed signs up to simultaneous inversion. In each sender flipping just the link signal must destroy a split triangle. Thus every prescribed edge has seven distinct centres in $M$ with legs of opposite sign to that edge. The graph on $M$ with any one root already fails signing by its formula.

For each $i\in S$ build a private layer $Y_i$ sharing all of $Q$, with no edges across private layers. Here are details of the selector adapted from [31 §§2–4](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md).

* Give each core vertex $v$ a marker $p_v$ seeing it. Use a full binary tree with one leaf per core triangle, each leaf seeing the three corresponding markers. Each internal node contributes a pair joined by an edge, each end seeing all the leaves in its own child subtree. These private vertices form the selector $T$.
* The private edges and marker contacts are bare. In a safe set with $j>0$ leaves, $j-1$ branching nodes lose their pairs and at least one core-marker pair is empty, by any chosen triangle leaf. With no leaf, use one per pair. Thus $Q\cup T$ has safe cap $q+\ell-1$. For a triangle $H$ its leaf, one compatible end per internal pair and all markers outside $H$ give $D_H$ of size $q+\ell-3$, with no edges in $D_H\cup H$ except the triangle.
* Partition $T$ into singleton coordinates except that **all root markers** form one final coordinate. Denote the ordered coordinate set by $O$, and the union of selector parts in $P\subseteq O$ by $T_P$. To each part add $b$ independent extras forming with it a group $G_t$. Put $c=b|O|+q+\ell-1$. For each proper $P\subsetneq O$, add an independent set $Z_P$ of size $c-b|P|-\alpha(T_P)$ using independence in the selector. Choose $b>|T|+4dq+10$. This leaves at least $3q$ surplus per root after assigning one point to each core vertex. Divide the surplus as evenly as possible among roots. Each point assigned to $v$ sees $v$ and the group at the first omitted coordinate, except for $p_v$ if present.
* At each coordinate put a complete bipartite switch with shores 0 and 1 each of size $l$ larger than the order of all nonswitch vertices of this layer including $Q$. Group $G_t$ sees shore 0 there. Every point of $Z_P$ sees the shore opposite the membership bit of $P$ at each coordinate. These are all edges. The two lists at the first omission are opposite, and the marker exception prevents a triangle with $v$. The grouped part is independent. Thus the added edges remain bare.

Set $k=l|O|+c$. We need four properties.

**Cap.** A safe set on $Q\cup Y_i$ has size at most $k$. An empty switch suffices by the choice of $l$. Otherwise the occupied shores give a pattern $P$. Only groups in $P$ can contribute, and only the matching pattern set can occur. For the full pattern use the selector bound plus extras. For proper $P$ the groups give at most $b|P|+\alpha(T_P)$. Match core vertices to different assigned points in $Z_P$ to bound their combined contribution by $|Z_P|$.

**Private covers.** Every $y\in Y_i$ belongs to a host-independent $k$-set $T_i(y)$ inside $Y_i$ containing a neighbour of every core vertex. Take full shores with the chosen bits. In the full pattern take all extras, all markers and one per internal pair. In a proper pattern take available extras, a maximum on $T_P$ and all of $Z_P$. The full pattern, the empty pattern and the single-coordinate patterns cover the groups and switches, and each proper pattern covers its own $Z_P$.

**Response.** On either terminal side let a row be independent on $Y_i\cup M$. Edges inside $M$ may have changed arbitrarily if all link pairs that are edges of the prescribed union retain their side status. There is a disjoint independent $k$-set on those labels. Choose opposite to a touched shore, and at untouched switches choose bit one precisely when the row misses the group. The chosen shores and available groups miss the row.

For the full pattern, fix any root $a$. The row misses both ends $x,y$ of some opposite link edge there. Otherwise assigning the side sign to its link contacts and the other sign elsewhere solves the formula. Use $D_{axy}$ with $x,y$, the extras and the chosen shores. For proper $P$, only points of $Z_P$ can conflict with the private cover. If a switch was touched, the row cannot contain any such point. Otherwise it hit the first omitted group. A conflict requires the row to hit that group only at $p_v$ and to contain a point assigned to $v$. For a nonroot replace that unique conflicting point by $v$, which is absent from the row and compatible since its marker is omitted. For a root $v$, only the last group was omitted. Return to the full construction **at this root**. All extras and every other root marker were missed and no switch was touched. This proves the response even for overlapping links. The only two core points ever used together are endpoints of one opposite link edge.

**Link witness.** For a present link edge $xy$ and any of its seven opposite centres $z$, use the full pattern with $D_{xyz}$, all extras, full chosen shores and $x,y,z$. This has size $k+1$ and the sole side edge $xy$.

## 4. Outer classes, exact cap and execution

Let $W$ consist of seven private markers per core vertex seeing that vertex, with $w=7q$ points in all. Let $h=q+w+\sum_i|Y_i|$. Add independent classes indexed by $J$, of sizes
$$
 |U_0|=m-w-1,\qquad |U_i|=m-k\ (i\in S),\qquad |U_j|=m\text{ otherwise}.
$$
Join classes completely on edges of $J$. All $S$ classes see all of $W$. A point of $U_j$ sees one prescribed private cover $T_i(y)$ for each $i\in S\cap N_J(j)$. Use every tuple of choices at least $h+20$ times, filling surplus slots by repetition. Choose $m>h+20$ sufficiently large to do this. These are all contacts.

Adjacent classes cannot contact a common layer or both see $W$, by triangle-freeness of $J$. Their private prescriptions are independent, and no class sees $Q$. Thus all new edges are bare. This proves the host and link requirements. Marking for the walk stays frozen.

A safe selection of size at least $C-2$ represents eight classes forming a support $t$, since $7m+h<C-2$. It omits at most $h+2$ points of any represented class. Every $i\in S\setminus t$ has a neighbour in $t$ by maximality, so repetition excludes all of $Y_i$. If $b_t$ counts omissions in the represented classes, the following bounds result.

* If $t\in\mathcal B$ every layer is excluded. Matching $Q$ to markers bounds $Q\cup W$ by $w$. The total is at most $C-1-b_t$.
* If $t\in\mathcal A$ at least one $S$ class occurs, excluding $W$. Sum the $k$ bounds for the represented layers, counting the core at least once. The total is at most $C-b_t$.

All classes on any $t\in\mathcal A$ with one private cover per represented layer are host-independent of size $C$. Thus the cap is exact. In either side of any terminal signing every independent set is ambient-safe. Every independent $C$-set therefore contains all represented class points and meets an $S$ class. Take two disjoint rows each with one point of every $S$ class. These are independent top hits. Their new vertices $p,q'$ may be joined.

**Execution.** At each stage with a surviving root, that root is live by minimizing a noncolourable witness inside it and $M$. No vertex outside the core is live, since all marked edges are in the core. In the notation of [Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean) let $M'$ count marked neighbours in the live set and $B'$ count bare neighbours in the remaining set. We have $M'\le q-1$ on the core. All core vertices have identical bare contributions from $W$, none from the classes, and the same marker and base assignments per layer. Surplus gives each surviving root more than $3(q-1)$ extra bare contacts compared with any nonroot. No such contact is lost. Both maximizations $2M'+4B'$ and $3M'+2B'$ thus select roots. With two or more roots the first trial fails without consuming a deletion. The adaptive deletion leaves another witness. The last first trial succeeds since $M$ is colourable. This verifies the stopping rule for every tie, independently of which admissible witness floors are recorded.

## 5. Seven edits cannot produce a triple

Fix any signing and one side, then a final old graph $K$ of distance at most seven. We may assume $K$ triangle-free with independence at most $C$. Call independent sets of sizes $C,C-1$ tops and nears. Inserting a nonedge with seven distinct common neighbours is impossible. The seven old two-edge paths are edge-disjoint, requiring at least seven erasures besides the insertion.

The following pairs, when used as nonedges, are protected in this sense.

* Within or between classes on an independent support use a common adjacent class by diameter two. Between $U_j$ and $Y_i$ with $j=i$ or $ij$ a nonedge, use a common adjacent class prescribing a cover through the given private point. Between distinct private layers use simultaneous prescriptions in $U_0$.
* Within $W$ and between $W$ and any class on a support through 0 use common $S$ classes. Between $U_s$ for $s\in S$ and any core point in $M$ use its seven markers in $W$.
* An opposite link edge has its seven private centres.

Define $D_1\subseteq S$ by a toggle internal to $Y_i$ or between $Y_i$ and $M$. Let $Z$ consist of indices of insertions from $U_j$ to $M$. Thus $Z$ avoids $S$.

**Extra charges for insertions.** For eligible $X$ put $x=X\setminus S$ and $D=x\cup D_1\cup Z$. Suppose each edge of $E(X)$ already costs a distinct erasure between its two classes or from one of those classes to the layer indexed by the other. Then $|D|\le7$ by §2. At least $c(D,X)$ edits are required, none of them at $W$ or internal to $M$. Indeed $|D|-|x|$ further edits are needed for the indicated damage outside $x$. For every $j\in D\setminus(S\cup x)$ take an inserted edge $uv$ from $U_j$ to $M$. For each $i\in N_J(j)\cap(S\setminus D)$, the prescribed cover of $u$ in $Y_i$ contains a neighbour of $v$. That neighbour still sees $v$ as $i\notin D_1$. Thus a class-to-layer erasure at $(j,i)$ is compulsory. These erasures are distinct, external to the damage counted above and outside the charges to $E(X)$ since $j\notin X$. This proves the sum in (1).

**No present link edge can be erased.** Apply the last count with $X=S$. Then $x$ is empty and $E(X)$ is empty. If $xy$ were erased inside $M$, $c(D,S)\le6$. By (1) choose a single-layer support in $\mathcal P$ avoiding $D$. Take its classes with the §3 link witness for its sole layer. At most six insertions remain, so one of the seven centres has neither leg inserted. The classes are protected and the support avoids $Z$ and $D_1$, so the resulting set is independent of size $C+1$. This is impossible.

**Project a row.** A candidate row $A$ must be independent in $K$ and hit all its tops. Put $R=\{j:A\cap U_j\ne\varnothing\}$. Form $X$ by adjoining to $R$ every $i\in S\setminus R$ such that for each $j\in R\cap N_J(i)$ some $U_j$ to $Y_i$ contact was erased. An empty list qualifies. Each edge of $E(X)$ costs an erasure of the kind counted above. Inside $R$ use row independence, and for an added index use the defining condition. Added indices are mutually nonadjacent. Moreover the **union** of these edge sets over any number of rows costs at most seven, since each old erasure has only one index pair.

Suppose $t\in\mathcal A$ misses $X$. Take its classes. For each $i\in S\cap t$ choose a neighbouring $j\in R$ whose incidences to $Y_i$ suffered no erasure. Take the prescribed cover of a point $u\in A\cap U_j$. It misses $A$ and is still independent because it remains in $N_K(u)$. Protections across layers and to the classes on $t$ make the union a top missed by $A$. Hence $X$ is eligible.

**The row misses $W$.** For $i\in S\setminus R$ we must have $i\in L(D)$. Otherwise choose a single-layer support through $i$ avoiding $D$. It misses $R$ since it avoids $x$ and its only $S$ index is $i$. Layer $i$ and its core contacts are intact. The disjoint response from §3 is valid because all prescribed link edges retained their status. It joins the classes of the support independently since these avoid $Z$ and are protected against insertions to the layer. This gives a missed top. Thus $|L(D)|\ge8-|R\cap S|$. If $A$ met $W$ it would require at least $|R\cap S|$ additional erasures to $W$. By (1) the total would be at least eight.

**Two rows together.** For any two candidates on this same $K$, the second assertion of §2 provides a support in $\mathcal B$ missing both projections. Its entire classes with all of $W$ form a protected independent set of size $C-1$ missing both rows. The two new vertices must be adjacent or this near gives size $C+1$. Three candidates therefore force a triangle, regardless of repetitions or reselection.

## 6. Eight suffice

Retain the adjacent $p,q'$ of §4 with unchanged contacts. Select one fresh representative in each class indexed by $\{0\}\cup S$. Erase their eight star edges and give a third vertex exactly those nine contacts, with no new edge to the retained pair. This is triangle-free.

In any independent selection at most two new points occur. If the old part contains both ends of an erasure, set aside all nine representatives. No remaining point of $U_0$ or any $S$ class occurs, by the selected leaf and centre. The remaining class indices are independent and can be augmented by 0, hence number at most seven. The bound is $7m+h+9+2<C$. Otherwise the old part was independent before edits. Only old parts of size at least $C-2$ need checking. For $t\in\mathcal A$ each selected new vertex forces a different omission in the represented classes, since all rows meet them and are disjoint. For $t\in\mathcal B$ the unit of slack pays for at most one of $p,q'$ and the third vertex forces a class omission at 0. This checks the final cap on every trace. It proves the claimed upper bound and at $d=3$ gives an explicit comparison with the full order.

## 7. Two ways to leave the obstruction

**Change the deletion.** If all links are identical and individually minimal, deleting just one common link vertex makes the host signable. Restrict a good signing of the remainder off all roots and this vertex. The removed clauses include at least one per formula, so assign the remaining spokes separately. Bare edges do not matter and no triangle sees two roots. The original host is noncolourable, hence its signing deletion distance is one, while every adaptive execution has length $d$. This shows why a cost statement about adaptive sides does not determine the cost of the unrestricted bridge.

**Change the comparison.** The order is $35m-w-1-8k+h<36m$. From the ordinary matching construction of [Live §1](../../Traces/Live.md), merging two graphs of equal exact rank $r$ gains $r$ points at rank $2r$. Rank is exact by one entire original maximum and all new points. Start with 64 copies of $\lfloor C/64\rfloor$ disjoint edges and perform six balanced levels, then use disjoint edges for the leftover cap. This gives
$$
 M_3(C)\ge 2C+192\lfloor C/64\rfloor\ge5C-189.
$$
For our sufficiently large $m$ this exceeds even the full host order, at every fixed $d$. In the opposite direction, deleting the **entire** core leaves the independent $C$-sets exhibited in §4 untouched. So peeling off that core alone does not give a smaller-cap comparison. At the displayed order a triangle-free comparison exists and has zero marks. The costly host is excluded from the minimum-marked first-failure regime.

The proof scales with the degree in the projection tests of §2. More generally an $r$-regular triangle-free graph of diameter two and independence $r\ge2$ satisfying those three tests with $S=N(0)$, support size $r$ and budget $r-1$ gives exact price $r$. Use $r-1$ markers and senders per requirement, $r$ layers, cap $rm$, and the same star on $N[0]$. In the choices of class size and repetition take $m>h+2r+10$ and repeat each tuple at least $h+2r+10$ times. In the damaged-star case the bound becomes $(r-1)m+h+(r+1)+2<rm$ and every undamaged count is unchanged after replacing eight by $r$. This gives a finite sufficient test for raising the price. We do not know whether it holds for unbounded $r$.
