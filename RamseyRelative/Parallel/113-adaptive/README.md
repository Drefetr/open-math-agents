# 113 · Choose the quartet after seeing the sites

**Two quartets are sometimes necessary and sufficient.** For the fixed ordered mixed rows and fifteen-site template of [Guard §1](../../JointRepair/Guard.md), the list-dependent coverage test strictly contains the common-guard test, even allowing the latter to redesign every optional contact and choose any four deleted labels. The separation below also rules out one quartet tested separately against all four full unions. This compares universal coverage tests. The [six-label example](#six-optional-labels-are-necessary-and-sufficient) gives the strongest simultaneous separation here. All examples are local.

| Host order | Exact optional labels needed for cap preservation | Input, prescribed and repaired caps |
|---|---:|---|
| [84](#tight-separation-at-the-input-cap) | 1 | 48, 49, 48 |
| [167](#simultaneous-failure-of-all-single-independent-guards) | 2 | 95, 96, 95 |
| [195](#three-optional-labels-are-necessary-and-sufficient) | 3 | 92, 93, 92 |
| [403](#four-optional-labels-are-necessary-and-sufficient) | 4 | 160, 161, 160 |
| [461](#five-optional-labels-are-necessary-and-sufficient) | 5 | 172, 173, 172 |
| [863](#six-optional-labels-are-necessary-and-sufficient) | 6 | 296, 297, 296 |

Base commit `6c673c32fa0c636a110600bbd9a2e112e86d5bea`. This is a paper proof with a Python replay. No new compiled Lean or conjectural step is used.

## Transfer theorem

Use [Bare §§1–2](../../JointRepair/Bare.md) with the original finite simple $K_4$-free graph $G$, $S(G)\le C$, safe cycle roots $x,u,y,v,w,l$ about $a$, fixed minimum ambient rows of losses $10,9,9$ and the bare five-tip data. Thus $D=V\setminus(X_j\cup X_k)$ leaves fifteen labels outside, including all roots. Write $T_{rs}=N(r)\cap N(s)$, $H=D\cap T_{vw}$ including $p$, $T=D\cap T_{ux}$ of size four, $J=H\cap T$, $Q=T\setminus J$, $R=D\setminus(T\cup\{p\})$. Here $up$ is bare and $x$ misses $p$. For $r=u,x$ respectively take $A,B$ inside $(R\cap N(r))\setminus H$, including the tips in $R$ with partner $y,l$ respectively and all such domain points joined to $J$ by an edge supported in $D$. Support always means a common neighbour in $D$.

For a family of deleted labels require ambient safety and the following coverage with guards $W_r\subseteq D$.

1. Each bare contact of $r$ in $D$ belongs to $W_r$.
2. Each supported edge in $G[D\cap N(r)]$ meets $W_r$.
3. Each tip in $D$ of an edge $rs$ within the family belongs to $W_r\cup W_s$.

Assume this explicitly for the six roots with empty guards at $y,l,v$, $H$ at $w$, $A\cup H\cup Q$ at $u$, and $B\cup Q$ at $x$. These are the ordinary hypotheses of [Guard.lean](../../JointRepair/Guard.lean). For any subfamily whose guards a selection avoids, we can adjoin it to an intrinsically safe selection in $G[D]$. Marks there persist in $G$, and the tests exclude every mixed bare edge and both types of mixed triangle.

Use the triangle-free graph $F$ given by GUARD in [bare.py](../../JointRepair/bare.py), bits numbered from zero. Prescribe $A,B,H,Q$ on the sites of masks $192,52,3840,28672$ respectively. Choose final rows $U_i\subseteq D$ containing their prescriptions, independent in $G[D]$, with disjoint rows across each site edge. **Fix these rows once.** For each list below require a safe quartet $P_I\subset V\setminus D$ passing the three tests with the same guard $K_I=\bigcup_{i\in I}U_i$ at each of its members.

| List | Sites | Payment in the example |
|---|---|---|
| 1 | 0,3,6,12 | $x,y,w,a$ |
| 2 | 0,6,7,14 | $x,y,w,a$ |
| 3 | 0,6,12,14 | $x,y,w,11$ |
| 4 | 1,3,6,12 | $x,y,w,a$ |

Then replacing the fifteen deleted labels by $F$ with these rows preserves order, clique exclusion and cap and strictly decreases marks.

**Proof.** Keep $G[D]$ unchanged. No triangle meets a site by the three legality conditions. Thus all new edges are bare, and recomputing marks gives exactly the intrinsic marks of $G[D]$, losing at least the marked edge $yv$. A safe output projects to an intrinsically safe $E$ in $D$ and independent sites avoiding all contacts with $E$. Start with $y,l,v$. Add $w$ if the list hits the $H$ group, $u$ if it hits all of $H,Q,A$ groups, and $x$ if it hits both $Q,B$ groups. Their guards are missed. The replay enumerates all $2^{15}$ masks, retaining precisely independent ones and comparing their sizes with this count. Exactly the four displayed sets fall short. Each misses $E$ in its full row union and so returns its own quartet. This proves the cap. The order is $|D|+15=|R|+20$. At a least failing cap and order $M(C)+1$ with globally minimum marks this contradicts minimality. No structural induction hypothesis is used.

Every displayed list contains 6 and meets both $\{0,3\}$ and $\{12,14\}$. Hence every union contains Guard's
$U_6\cup(U_0\cap U_3)\cup(U_{12}\cap U_{14})$, proving inclusion.

## Exact simultaneous constraints

Assign to each $z\in D$ one set $L_z$ of sites containing its mandatory mask (bitwise union of applicable groups). Require $L_z$ independent in $F$ and $L_z\cap L_t=\varnothing$ on every $zt\in G[D]$. These are exactly legality by transposition. For each safe candidate quartet $P$ form a family $\mathcal B(P)$ of singletons from tests 1 and 3 and endpoint pairs from test 2, without filtering by guards. Require for each displayed $I$

$$
\bigvee_P\ \bigwedge_{b\in\mathcal B(P)}
\left(I\cap\bigcup_{z\in b}L_z\ne\varnothing\right).
$$

This is necessary and sufficient for the stated test, with $U_i=\{z:i\in L_z\}$. A single site in $I$ suffices for each term. It is also exact for universal restoration of a fixed $P$ to every compatible $E$. A missed singleton itself witnesses failure, and a missed pair is intrinsically safe by support. The empty selection checks $P$ itself.

**Allowing dependence on the selection.** The three free roots give $|E|\le C-3$. Sizes at most $C-4$ already fit four sites. Only $|E|=C-3$ needs a fourth label for the cap argument. For these sizes and each compatible $I$ one may ask for any safe $P$ with no $b\in\mathcal B(P)$ contained in $E$. This is exactly safety of $E\cup P$ by the mixed-conflict proof above. In fact the input cap rules out such a quartet at equality. Consequently the exact simultaneous constraint for this version is just

$$
 I\cap\bigcup_{z\in E} L_z\ne\varnothing
$$

for every displayed list and every intrinsically safe $E$ of size $C-3$. It is necessary even for the output cap itself since a missed selection combines with all four sites. It suffices by the ordinary argument. One may restrict to $E$ missing $A,Q$ since those contacts are mandatory. Such a tight selection must contain $p$ and meet $B,H$ by [Bare §2](../../JointRepair/Bare.md) (otherwise add $u$ when $p$ is absent, $x$ when $B$ is missed or $w$ when $H$ is missed). For $u$, all remaining contacts lie in $R$ or $J$, with marked spokes, and supported edges between these parts are covered by $A$, as are the crossing tips at $uy$. This uses Bare's crossing and return assumptions. No row may change between selections.

## A realizable separation

Use labels 0 through 5 for the cycle in order, 6 for the hub, $Y=7,\ldots,10$ and $L=11,\ldots,14$. In $D$ take $H=\{p\}=\{15\}$, $A=\{16,17\}$, $B=\{18,19\}$ and $Q=\{20,21,22,23\}$. Besides cycle and hub spokes give $Y,L,p,A,B,Q$ respectively the root neighbourhoods
$\{y,v,w\},\{v,w,l\},\{u,v,w\},\{u,y\},\{x,l\},\{x,u,y,l\}$.

Add two disjoint copies $Z,Z'$ starting at labels 24 and 35 of the Mycielski graph of a pentagon. In local order take cycle vertices $v_i$, their copies $d_i$ seeing $v_{i\pm1}$, then one apex seeing all copies. Join $Z$ completely to $Y\cup\{a\}\cup Q$ and $Z'$ to $L\cup A$. Include no further edges. The replay checks clique exclusion by independent common neighbourhoods, the ordinary tests, and the three minimum prices. For each pair delete endpoints and all tips, then at each end delete bare contacts and cover the remaining link edges. This is exact for ambient pair return since each remaining link edge is ambient-marked by the end itself. The two exclusive sides are disjoint. The replay tries every smaller cover on each side. Chosen extra deletions are $l,y,p$ for $ux$, $u,w$ for $yv$, and $v,x$ for $wl$. Thus $J$ is empty and the chosen rows have the required exteriors.

Colour each block with classes $a_1,a_2,a_3,a_4$ by putting cycle indices $\{0,2\},\{1,3\},\{4\}$ with their corresponding copies in the first three classes and the apex in the fourth. Write primes for the second block. Add exactly these contacts to the prescribed rows.

| Site | Added contacts |
|---|---|
| 0 | $a_3\cup a'_1$ |
| 1 | $a_4$ |
| 3 | $a_2$ |
| 6 | $a_1$ |
| 7 | $a_4$ |
| 12 | $a'_2$ |
| 14 | $a'_3$ |

The rows are legal (in particular 1 and 7 are nonadjacent). Lists 1, 2 and 4 cover three colours of $Z$ each. List 3 covers three of $Z'$. The remaining class is independent. The designated top has only its block in $D$, all spokes marked, and no shared exterior contact with $x,y,w$. Those three are independent with independent marked exterior neighbourhoods. This verifies the payment table.

**Why no legal redesign can use one quartet.** Every site in these lists has a neighbour in each of the $B,H$ site groups, as checked from $F$. Thus no such union contains any point of $B$ or $p$. Among roots, $u$ is excluded by $up$, and at most one each of $x,l$ and $v,w$ is possible by their uncovered tips. At most three roots qualify.

Every other deleted label sees an entire block whose edges are all supported in $D$ via $Q$ or $A$. Covering its link needs at least three independent rows on that block. Otherwise the rows and the independent uncovered remainder would three-colour it. In a three-colouring the copies avoid the apex colour, so replacing each cycle vertex of apex colour by its copy's colour properly two-colours the odd cycle, impossible.

For list 2, sites 6 and 7 already see $A$, excluding $Z'$. Only two rows remain for that block. For list 3, sites 12 and 14 already see $Q$, excluding $Z$. Thus list 2 must use a top from $Y\cup\{a\}$ and list 3 a top from $L$, with neither allowed to use the other's type. This proves the first forced split at list 3 in the displayed order, for all assignments. It excludes Guard §1's common shield by inclusion. The argument also persists on adding arbitrarily many extra exterior vertices seeing just $v,w$ to $H$. They require only the prescribed $H$ rows, and introduce no new conflicts for the payments (the new spokes are marked). The original price lower bounds persist by the same exclusive link edges and bare $up$, and the same covers work.

## Replay and limits

Run `python -B adaptive.py` here with Python 3.10+ and assertions enabled, standard library only. It imports the pinned JointRepair modules including [guard.py](../../JointRepair/guard.py) and runs the linked [GuardFamily](../../JointRepair/GuardFamily.md) control. Exact cap computations group identical open neighbourhoods (any selected twin allows all twins), then minimize deleted weight hitting every bare pair and triangle by branching on deleting or retaining a class. Retaining it removes it from constraints and forces out every pair partner. Counts below are unoriented.

```text
Guard family 21 linked True order 101 input 51 profiles 52 52 52 repaired 51 marks 619 to 311 traces 45
order 46 cap 31 prices 10 9 9 marks 267 to 106
(0, 3, 6, 12) -> (0, 2, 4, 6)
(0, 6, 7, 14) -> (0, 2, 4, 6)
(0, 6, 12, 14) -> (0, 2, 4, 11)
(1, 3, 6, 12) -> (0, 2, 4, 6)
no universal common quartet
```

The first remaining obstruction is simultaneous hitting of the tight selections under row legality in a minimum-marked failure. In the original example even $D$ minus $A,Q$ has only 25 points, below 28. The separation concerns the coverage hypotheses alone. It gives no separation from other edits or a failure of Ramsey comparison. [JointRepair.lean](../../JointRepair/JointRepair.lean) and [SplitSites.lean](../../JointRepair/SplitSites.lean) supply the existing projection and profile background. The list-dependent change is proved above independently.

## Tight separation at the input cap

**Theorem.** There is a mixed host on 84 vertices with minimum prices $10,9,9$ and exact safe cap 48. The prescribed rows alone give exact cap 49. List-dependent coverage gives exact cap 48 with 231 marked edges in place of 468. No legal choice of rows admits Guard §1's universal backup quartet, even with the four full unions tested separately for one common quartet.

### Extension of the example

Keep the labels and joins of the 46-vertex example, with the following changes. When enlarging a vertex use independent twins with the same open neighbourhood, extending joins completely between enlarged classes.

* Enlarge $B$ to three vertices and join $A$ completely to $B$. Add five points $H_0$ seeing precisely $v,w$ and all of $Q$. Now $H=H_0\cup\{p\}$.
* In $Z$ enlarge $d_0$ and the apex to five vertices each. In $Z'$ enlarge the corresponding vertices to four each. Write $X$ for these four classes together, of total size 18.
* Give each of the other nine vertices in each block its own new pendant neighbour. Let $W$ be these 18 leaves.

All the new joins between $A,B$ and between $H_0,Q$ are bare by disjoint neighbourhoods. The leaves have bare spokes. A twin expansion preserves clique exclusion, and each point of $H_0$ has triangle-free neighbourhood. The new bare joins cannot create a clique of size four. Root contacts give exactly the same extra price deletions as above. The replay repeats minimum-cover verification, the ordinary tests and the clique audit on this graph. In particular $J$ stays empty, $up$ stays bare and $|D|=69$, $|R|=64$.

### Exact input cap

Use the following disjoint partition of the entire host. All bounds use ambient marks.

| Part | Bound | Reason |
|---|---:|---|
| $A,B,x,l$ | 4 | At most one shore of the bare join. Taking any $B$ forbids the full pair $xl$, and $|A|=2$. |
| $Q,H_0,v,w$ | 6 | The same argument with $|Q|=4$ and $|H_0|=5$. |
| $u,p$ | 1 | Bare edge |
| $y$ | 1 | Singleton |
| The 18 leaf pairs | 18 | One per bare pair |
| $Y\cup\{a\}$ and the two enlarged classes in $Z$ | 10 | Three parts of size five with all cross edges |
| $L$ and the two enlarged classes in $Z'$ | 8 | Three parts of size four with all cross edges |

A selection meeting all three parts in either last row contains a triangle. Summing gives 48. Set
$$
 E=B\cup H\cup X\cup W.
$$
It has size 45 and is intrinsically safe on $D$. Its only edges are the two complete bipartite joins between enlarged classes, supported respectively by $Q$ and $A$ within $D$. Adjoin $y,l,v$ by ordinary coverage to attain 48 in the input.

### Both output caps and the universal exclusion

With just the prescribed rows $E$ avoids the contacts of **each** exceptional list, so all four give 49. No list can give more. Ordinary lists transfer in full, and every exceptional list transfers three of its four sites by the free roots.

Use the payment table and row additions above, giving each twin the colour of its original and no added contacts to leaves. Prescribe the enlarged $B,H$ in full. The same three-colour covers of the relevant block still work because each omitted colour is independent. The replay verifies legality and all coverage tests directly. The transfer gives at most 48. For equality use $E$ with sites $12,13,14$, which are independent and see only $Q$ and possibly the second and third colours of $Z'$, all missed. Neither output has any triangle through a site. Recomputing the intrinsic marks on $D$ gives 231 in both.

The exclusion proof survives every optional row redesign. The same $B,p$ restrictions limit root-only payments to three. In list 2 the two $A$ sites still exclude all of $Z'$, and in list 3 the two $Q$ sites still exclude all of $Z$. Each block contains its original eleven vertices with all original edges supported in $D$. Two independent rows cannot cover these edges by the pentagon argument. Thus the forced split holds on the very host with cap overshoot.

This is a separation of **Guard §1 coverage**, with real overshoot before augmentation. A weaker test asking only to hit all tight selections can succeed with a single contact here. In fact any intrinsic selection of size 45 compatible with a prescribed exceptional list extends by $y,l,v$ to equality in every partition bound. Since no top is then selected it contains all of $X$. Site 6 alone can therefore hit every such selection by one point of the enlarged $d_0$ in $Z$, which misses $A$ and belongs to no prescribed group. This distinction leaves open the general simultaneous hitting problem in a first failure.

### Tight replay

Run `python -B tight.py` in this directory with the same dependencies. It uses the shared constructor from adaptive.py, verifies the partition bounds by ambient subset enumeration on the small parts and complete joins on the large ones, checks the attaining sets, and repeats the independent-list and two-row exclusions. The upper bounds for the outputs follow from the transfer proof. This is a paper argument with a deterministic replay, with no new Lean claim.

```text
(0, 3, 6, 12) -> (0, 2, 4, 6)
(0, 6, 7, 14) -> (0, 2, 4, 6)
(0, 6, 12, 14) -> (0, 2, 4, 11)
(1, 3, 6, 12) -> (0, 2, 4, 6)
order 84 prices 10 9 9 exterior 45
caps 48 49 48 marks 468 231 231
```

## Simultaneous failure of all single independent guards

**Theorem.** One 167-vertex mixed host has exact safe cap 95, prescribed output cap 96 and adaptive output cap 95. Every single independent guard of [Bare §2](../../JointRepair/Bare.md) still gives 96, including every permitted enlargement of the two arm sets. Every Guard §1 universal quartet assignment fails. Two different quartets suffice on the same fixed output. The adaptive repair reduces the number of marked edges from 879 to 472.

For the literal 84-vertex host above this strengthening is impossible. Its partition forces every tight compatible selection to contain vertex 29, a member of $X$ in $R$ outside $A,B,H_0$. The singleton $A_2=\{29\}$ at sites 0 and 3 is legal and hits every exceptional list. We therefore give a new simultaneous example.

### Construction and input cap

Start with the **linked** $t=21$ graph of [GuardFamily §4](../../JointRepair/GuardFamily.md), exactly as returned by [guard.build](../../JointRepair/guard.py). Use its numbering, minimal $A,B$, and $H=H_0\cup\{p\}$. It has order 101, cap 51 and three complete tripartite blocks indexed by $a,Y,L$, with parts $c_i,d_i,e_i$. Here $A_0$ means the first arm part after removing $s_u$. As before $Y=\{7,8,9,10\}$ and $L=\{11,12,13,14\}$.

Add the same eleven-vertex graphs $Z,Z'$ as in the first example, starting at 101 and 112. Join $Z$ to $Y\cup\{a\}\cup Q$, and $Z'$ to $L\cup\{19\}$, where $19=\min A$ belongs to $A_0$. For each of the 22 new vertices add two private vertices making a triangle with it. Add no other edges.

Each old neighbourhood used for a join is independent. In particular the support point 19 misses $L$. No old edge gains a new witness. This also holds on restricting to the old exterior. The two new graphs are triangle-free before attaching the private triangles, so clique exclusion persists. The replay audits all common neighbourhoods and recomputes the minimum prices and ordinary coverage on the new host. The same three rows work with $J$ empty, $D$ of size 152 and $R$ of size 147. The only possible enlargements add $s_u$ to $A$ or $s_x$ to $B$ or both.

Any safe selection restricts to an old safe selection and takes at most two from each new triangle, giving at most $51+44=95$. The replay checks the old cap by the pinned exact solver.

### A family defeating every independent guard

Use 25 blocks, namely the old three and the 22 new triangles regarded as tripartite graphs with singleton parts. Form
$$
 E=B\cup H\cup\bigcup_i (\text{any two entire parts of block }i).
$$
Here and throughout this formula $B$ is minimal, even when testing enlarged prescriptions. The size is $21+5+22+44=92$. Every choice is intrinsically safe on the new $D$. The old portion is the first family in GuardFamily. The centres of the new triangles have no contacts with the selected old portion. Their mutual edges have witnesses in $Q$ or at 19, both omitted. Selected edges inside a private triangle have the third vertex as witness. No triangle survives. As an independent check, the replay tests the union of all choices for bare pairs and verifies that every triangle there meets all three parts of some one block. This certifies all $3^{25}$ choices without iterating through them. Returning $y,l,v$ gives equality in the input cap.

Any independent guard touches at most one part of each block. Omit that part, arbitrarily choosing one in untouched blocks. The fixed portion $B\cup H$ is outside the allowed guard domain. Every $E$ misses $A,s_u,Q$, and the exceptional lists avoid both the $B$ and $H$ groups, so even the enlarged prescriptions leave the chosen $E$ compatible with all four lists. Thus 96 is attained. The ordinary transfer and the free triple bound every such output by 96.

In fact the argument tolerates arbitrary placement of additional contacts from one independent set. Even if allowed into that set, points of $B\cup H$ cannot occur at any exceptional site because of adjacent mandatory rows. This proves the exclusion without restricting the search to a particular guard placement.

### Fixed adaptive repair and universal exclusion

Use the colour notation of the first example, applied to the new copies. In addition to the prescribed rows use exactly the following contacts.

| Site | Added contacts |
|---|---|
| 0 | $a_3\cup a'_1\cup d_a\cup c_L$ |
| 1 | $a_4$ |
| 3 | $a_2\cup d_a$ |
| 6 | $a_1\cup c_a$ |
| 7 | $a_4$ |
| 12 | $a'_2\cup d_L$ |
| 14 | $a'_3$ |

Use $x,y,w,a$ on lists 1, 2 and 4 and $x,y,w,11$ on list 3. In the first three hub payments the union covers both old hub contacts and three colours of $Z$. For label 11 it covers the old contacts in $A$, both $c_L,d_L$ and three colours of $Z'$. Its remaining old contacts in $B$ are independent with spokes marked via $l$ and have no edges to $Z'$. The replay checks legality, quartet safety and the three coverage tests on the full graph. Thus the cap is at most 95. For equality omit $c_a,c_Y,d_L$ in the old blocks and every new centre in the new blocks. The resulting $E$ accepts sites 12, 13 and 14. All output marks are recomputed inside $D$.

For **every** legal redesign the root-only bound of three still follows from $up$, the $xl$ tips in $B$ and the $vw$ tips in $H$. List 2 has two mandatory $A$ rows, so at most two independent rows can meet $Z'$. List 3 has two mandatory $Q$ rows, so at most two can meet $Z$. All edges of those graphs remain supported in the new $D$. The same three-colouring contradiction excludes all $L$ labels on list 2 and all $Y$ labels and the hub on list 3. This proves the universal Guard §1 failure independently of the tight-selection obstruction.

### Sharpness for hitting alone

Two adjacent labels suffice for the weaker cap test. Put $c_a$ at 6 and $d_a$ at 0 and 3, with no other additions. Both parts are singletons. Every compatible exceptional exterior projects to the old exterior with intrinsic safety preserved. It misses $A,Q,c_a,d_a$, so the original hub quartet returns to that old portion by the original coverage tests. Its old size is at most 47. At most 44 more points come from new triangles, giving at most 91 before adding the four sites. Ordinary lists transfer as usual, and the same equality witness with 12, 13 and 14 works. Thus the minimum number of distinct optional labels for cap preservation is exactly two. This projection gives no common quartet with universal coverage on the new exterior. The general hitting problem at a first failure remains open.

### Combined replay

Run `python -B combined.py` with the same dependencies. The script checks the old cap, the partition and all witnesses used in the bounds, the four payments and the two independent-row exclusions. The cap conclusions use the paper arguments above. There is no new Lean claim.

```text
(0, 3, 6, 12) -> (0, 2, 4, 6)
(0, 6, 7, 14) -> (0, 2, 4, 6)
(0, 6, 12, 14) -> (0, 2, 4, 11)
(1, 3, 6, 12) -> (0, 2, 4, 6)
order 167 prices 10 9 9 exterior 92
blocks 25 traces 847288609443
caps 95 96 95 marks 879 472 472
```

## Three optional labels are necessary and sufficient

**Theorem.** There is a single mixed host of order 195 with input cap 92, prescribed output cap 93 and adaptive output cap 92. Every legal repair using at most two distinct optional exterior labels has cap 93, including adjacent labels placed at arbitrarily many sites. The same holds for any number of optional labels forming an independent set. No universal quartet passes Guard §1 under any legal redesign. The four list-dependent payments work on one fixed output, reducing the marked-edge count from 643 to 324. For cap preservation alone the exact minimum number of optional labels is three.

Here we keep the fixed rows of the mixed instance, the unedited exterior, the graph $F$ and the four prescribed site groups of the transfer theorem. We count the distinct exterior points in added incidences, even allowing extra incidences of already prescribed points. The 167-vertex example itself admits the two-label repair proved above. The construction below replaces the blocks responsible for that repair.

### Local choices

Use the square of a seven-cycle, with vertices numbered modulo seven and edges at cyclic distance one or two. Call $c=\{0\}$ and $d=\{1,5\}$ its two designated sets. Each is independent. All edges are marked and the triangles are exactly the consecutive triples. A safe set therefore has size at most four by summing the seven triple constraints. The maximum sets are the rotations of the two sets with masks 27 and 43 (bit zero first in significance). This can also be checked by testing the 128 masks. For every pair there is a maximum set missing it. Indeed the omitted triples of the representatives are $\{2,5,6\}$ and $\{2,4,6\}$, and between them they realize all three cyclic distances. An independent set has size at most two by spacing. Every maximum set hits $c\cup d$, since its complement $\{2,3,4,6\}$ contains a triangle.

The other local choice is a bare five-cycle. Its five maximum safe sets are its nonedges, each of size two. Deleting any pair leaves a nonedge by triangle-freeness, and again every independent set has size at most two. We will preserve all these local safety rules when attaching the blocks.

### Host

Take the cycle, hub and deleted sets $Y,L$ as in the 46-vertex example. Use the following exterior sets with just the indicated root neighbours. All are independent.

| Set | Size | Roots |
|---|---:|---|
| $\{p\}$ | 1 | $u,v,w$ |
| $A$ | 2 | $u,y$ |
| $B=B_1\sqcup B_2$ | $7+7$ | $x,l$ |
| $H_0$ | 6 | $v,w$ |
| $Q$ | 4 | $x,u,y,l$ |
| $\{z\}$ | 1 | none |

Join $B$ completely to $A\cup Y\cup L\cup\{z\}$ and $H_0$ completely to $Q$. Take six disjoint seven-cycle squares.

* In the first, join $c_a,d_a$ to $a$, and separately join $c_a$ to $y$ and $d_a$ to $w$.
* In each of the other five join both designated sets to $L\cup\{z\}$, and separately join $c$ to $B_1$ and $d$ to $B_2$. Denote the respective unions over these five blocks by $c_L,d_L$.

Add the original eleven-vertex Mycielski graphs $Z,Z'$ joined respectively to $Y\cup\{a\}\cup Q$ and $L\cup A$. Through each of their 22 points put a separate five-cycle using four fresh vertices. Add no other edges. Each of these cycle edges stays bare. All edges in the seven-cycle squares were already marked.

[three.py](three.py) builds the graph, tests every edge for an independent common neighbourhood, checks ordinary coverage and recomputes the minimum prices using the exclusive-link cover procedure above. The same extra deletions $l,y,p$ for $ux$, $u,w$ for $yv$ and $v,x$ for $wl$ give the chosen rows. Here $D$ has order 180, $H=H_0\cup\{p\}$, $T=Q$, $J$ is empty and $R$ has order 175. The full $u,x$ neighbourhoods on $R$ are exactly the two crossing sets $A,B$, leaving no arm enlargement. All support checks below are on this $D$.

### Upper bound by disjoint parts

First leave out the hub $a$. Bound the contribution from each of the following disjoint parts in any ambient-safe selection.

| Part | Upper bound |
|---|---:|
| $A,B,x,l,Y,L,z$ and the five squares at $L$ | 35 |
| $H_0,Q,v,w$ | 7 |
| $u,p$ | 1 |
| $y$ | 1 |
| The square at $a$ | 4 |
| The 22 five-cycles, including their centres | 44 |

For the first part the squares allow 20. If $B$ is missed, the remaining labels contribute at most $2+2+4+4+1=13$. If $B$ is hit, bare joins exclude $A,Y$, and $xl$ cannot be taken in full. With only one $B$ shore hit, at most $7+1+5=13$ remain outside the squares. With both shores hit, $B,x,l$ contribute at most 15. Taking even one point of $L\cup\{z\}$ then forbids every designated point of the five squares by triangles with the two selected shores. Each square loses at least one, paying for all five possible extra labels.

In the second part, hitting $H_0$ excludes $Q$ by bare edges and forbids the full pair $vw$. Missing $H_0$ gives at most six. The third bound uses bare $up$. This proves the tabulated sum 92. If the hub is taken, exceeding 92 requires equality in every part. Then $y$ is taken, and the second part requires one of $v,w$. The hub and $y$ forbid $v$, so $w$ is taken. Triangles through the hub and $y,w$ now forbid $c_a,d_a$ respectively, contradicting equality in the hub square.

### Tight selections defeat all pairs

Take $E$ to be $B\cup H$ together with any local maximum in every square and every five-cycle. Its size is $14+7+24+44=89$. All these choices are intrinsically safe simultaneously in the following precise sense. In the union of the possible selections all bare pairs are internal to individual blocks, and every triangle is internal too. Edges from $B$ to the designated points of the five squares are supported by $z$. Edges between centres are supported by $Q$ or $A$. Neither type has a selected witness. The replay checks these statements by inspecting all edges and common neighbours on the union, including preservation of marks in $D$. Thus there are $14^6 5^{22}$ certified choices. Each accepts $y,l,v$ by ordinary coverage, proving input equality.

For any proposed pair of optional labels choose the local maximum in each block to miss the labels there. The same choice rule works for an arbitrary independent guard because its restriction to each block has size at most two. Points outside the blocks are either always missed or in $B\cup H$. Every site in every exceptional list is adjacent in $F$ to a mandatory $B$ site and a mandatory $H$ site. Thus points of the fixed portion $B\cup H$ cannot be added to any such site, regardless of how many incidences are allowed. All four lists now work with this same $E$, giving 93. The ordinary transfer and the free triple give the matching upper bound. This handles all legal placements, including any single independent guard of Bare §2.

### Two repairs and their different guarantees

For the **three-label cap repair**, add $c_a$ to site 6 and $d_a$ to both 0 and 3. The rows are legal. Every exceptional list misses these three points in its compatible exterior selection. If that selection had size 89, adjoining $y,l,v$ would attain 92 without the hub. The partition would require four points in the hub square, impossible without a designated point. This proves the cap and the sharp threshold of three.

For **adaptive coverage**, keep those additions and also put the following sets on the indicated sites, using the original colour notation for $Z,Z'$.

| Site | Further contacts |
|---|---|
| 0 | $a_3\cup a'_1\cup c_L$ |
| 1 and 7 | $a_4$ at each |
| 3 | $a_2$ |
| 6 | $a_1$ |
| 12 | $a'_2\cup d_L$ |
| 14 | $a'_3$ |

Lists 1, 2 and 4 return $x,y,w,a$. They cover all designated hub contacts and three colours of $Z$. List 3 returns $x,y,w,11$, covering $c_L,d_L$ and three colours of $Z'$. Its remaining contacts at 11 in $B$ are independent and marked via $l$. The script checks the three tests directly, legality of both repairs and the recomputed marks. For equality in both outputs choose $E$ avoiding $d_L$ and all centres by the local avoidance property, and use sites 12, 13 and 14.

The universal exclusion is unchanged. The uncovered fixed points $p,B,H$ rule out a quartet of roots. Any other label sees all of $Z$ or all of $Z'$. List 2 has two sites already seeing $A$ and list 3 has two already seeing $Q$. They cannot cover the supported edges of $Z'$ and $Z$ respectively with the remaining two independent rows, by the three-colouring contradiction. Thus list 2 needs a top from $Y\cup\{a\}$ and list 3 needs one from $L$, excluding a common quartet for any legal redesign.

### Replay and scope

Run `python -B three.py` with the same pinned dependencies. It checks all local safe sets in the actual graph and the compatibility of the product family, avoiding enumeration of the full product. The upper bounds and the quantifier over row assignments use the paper arguments above.

```text
traces 17951812744140625000000 size 89
(0, 3, 6, 12) -> (0, 2, 4, 6)
(0, 6, 7, 14) -> (0, 2, 4, 6)
(0, 6, 12, 14) -> (0, 2, 4, 11)
(1, 3, 6, 12) -> (0, 2, 4, 6)
order 195 prices 10 9 9 caps 92 93 92 marks 643 324
minimum optional labels 3
```

This local separation gives no bound on the number of optional labels needed in general. The simultaneous hitting question at a first failure remains open. No new Lean result is claimed.

## Four optional labels are necessary and sufficient

**Theorem.** On a single realizable mixed host of order 403 the input cap is 160. The prescribed output and every legal repair using at most three distinct optional exterior labels have cap 161. This holds for every placement, even with unlimited repetitions of labels and no independence requirement on the triple as a whole. Every single independent guard of arbitrary size also fails. No choice of legal rows passes the universal Guard §1 quartet test. List-dependent coverage repairs the host at exact cap 160, with 664 marked edges in place of 1005. For cap preservation alone the minimum number of optional labels is exactly four.

The comparison class is the same as for the three-label theorem above. We keep $G[D]$, the template and all mandatory contacts. The preceding 195-vertex host admits a three-label repair, so here we change its two types of blocks. All failures and both successful repairs below concern the resulting single graph.

### Replacement rule

Use the entire construction under **Three optional labels**, with these substitutions. In a cyclic graph of order $m$ and steps $S$, two residues are joined when their difference is in $S$ or $-S$ modulo $m$.

| Role | Copies | Order | Steps | Maximum safe size | Number attaining it |
|---|---:|---:|---|---:|---:|
| In place of the squares at $a,L$ | 6 | 16 | $1,2,4,7$ | 8 | 148 |
| In place of the cycles through the points of $Z,Z'$ | 22 | 12 | $2,3$ | 4 | 18 |

Use $c=\{0,3\}$ and $d=\{1,4\}$ in each order-16 block, with exactly the former joins at $c,d$. Both are independent. In each order-12 block use its point of $Z$ or $Z'$ as residue zero, adding eleven fresh vertices. Thus the order is $43+6\cdot16+22\cdot12=403$. The old numbering of the fifteen deleted labels still applies.

The local facts driving the construction are the following.

1. In **each** block, every set of at most three vertices misses some maximum safe set. The same is true of every independent set, regardless of size.
2. In each order-16 block every maximum safe set meets $c\cup d$.
3. Internal edges retain exactly their intrinsic marks after the joins. The order-16 edges are marked, and the order-12 edges are bare.

These are finite checks with a short exhaustive certificate in [threshold.py](threshold.py), called by [four.py](four.py). For each actual block $M$ the checker compares internal and ambient support on every edge. It enumerates the safe subsets of $M$ by extending each safe prefix with or without the next vertex, always testing marks on the entire block. It checks the largest size and number of maximizers against the table. For every triple and every independent set it finds a disjoint maximizer. Smaller sets extend to triples. For each first-type block it also tests all maximizers against its designated four points. No symmetry reduction or sampled support assignment is used.

The same replay audits clique exclusion, ordinary coverage, the minimum ambient prices $10,9,9$ and their union sizes. Here $|D|=388$, $|R|=383$, $T=Q$, $J=\varnothing$ and the only possible arm sets are $A,B$. In particular the change does not create an extra choice of prescriptions.

### Exact input cap and the lower bound on optional labels

The partition proof above depends only on the two local maxima and the loss of at least one point on avoiding $c\cup d$ in a first-type block. In general, writing $s,t$ for those maxima, the six bounds with the hub left out become

$$
 (15+5s),\quad 7,\quad 1,\quad 1,\quad s,\quad 22t.
$$

For clarity, the first bound allows $5s$ in the five blocks at $L$. If $B$ is missed or just one shore is hit, at most 13 further points occur in that part. If both shores are hit, $A,Y$ are excluded and $B,x,l$ contribute at most 15. Taking any of $L\cup\{z\}$ forbids both designated sets in all five blocks by triangles, losing five points to pay for at most five. The bound 7 comes from the bare $Q,H_0$ join and the $vw$ tips. The two units are for $u,p$ together and for $y$. Exceeding the sum with the hub requires equality throughout. This forces $y$ and one of $v,w$. The hub forbids $v$ with $y$, hence $w$ is present. The hub triangles with $y,w$ now exclude all of $c_a,d_a$, losing a point in the hub block. Thus the upper bound is $24+6s+22t=160$.

For equality take $E=B\cup H$ together with an arbitrary local maximum from each of the 28 blocks. The size is $21+6\cdot8+22\cdot4=157$. All $148^6 18^{22}$ choices are intrinsically safe on $D$. Indeed the only edges between the pieces in this union are the joins from $B$ to designated points and the edges between centres. They have witnesses $z$ and points of $Q$ or $A$, respectively, and form no triangle in the union. The checker verifies this product argument by checking support on every edge of the union and containment of every triangle and bare pair in one block. Adjoining $y,l,v$ attains 160.

Now fix **any** optional label set of size at most three. In each block choose a local maximum avoiding the restriction of the set. The same construction works for any independent guard by local fact 1. Outside the blocks the only selected points are in $B\cup H$. Every site in every exceptional list has a neighbour in each of the mandatory $B,H$ site groups, so no legal placement can put those points on an exceptional site. The constructed $E$ therefore accepts all four exceptional lists in the output, even if the optional labels were placed differently at every site. This attains 161. The ordinary assignment and the free triple on exceptional lists give the upper bound 161.

### Attainment with four labels and adaptive coverage

Put $c_a$ at 6 and $d_a$ at both 0 and 3. This uses four distinct labels in six added incidences. All exceptional lists exclude the four labels. A compatible selection of size 157 would extend by $y,l,v$ to equality in the input partition without the hub, forcing eight points in the hub block. Local fact 2 forbids this. The four-label repair therefore preserves the cap.

For the adaptive output also make exactly the further additions in the three-label theorem's table, using the new $c_L,d_L$. In particular the rows stay fixed across all lists. The payments are

| Sites | Deleted labels returned |
|---|---|
| 0,3,6,12 | $x,y,w,a$ |
| 0,6,7,14 | $x,y,w,a$ |
| 0,6,12,14 | $x,y,w,11$ |
| 1,3,6,12 | $x,y,w,a$ |

The hub lists cover $c_a,d_a$ and three colours of $Z$. The third list covers $c_L,d_L$ and three colours of $Z'$. The remaining contacts at 11 in $B$ have marked spokes via $l$. The replay checks legality, all three coverage tests with the full unions, and recomputed marks. For both outputs choose $E$ avoiding $d_L$ and all centres. This asks each block to avoid at most two points. Sites 12, 13 and 14 now attain 160 with $E$.

Finally, the universal obstruction uses only the unchanged joins. Missing $p,B,H$ in the guards excludes $u$ and allows at most one each of $x,l$ and $v,w$, hence at most three roots. Every other deleted label sees an entire supported $Z$ or $Z'$. In list 2 the two mandatory $A$ rows cannot meet $Z'$. In list 3 the two mandatory $Q$ rows cannot meet $Z$. Two independent rows cannot cover the corresponding edges by the Mycielski argument above, also checked by enumeration. Thus no common quartet works even against the separate full unions, excluding every Guard §1 assignment.

### Replay

Run `python -B four.py` here with assertions enabled and the same pinned dependencies. The previous `python -B three.py` uses the same checker with its original block data. The partition bounds and the argument over arbitrary placements are paper proofs. No new Lean theorem is claimed.

```text
traces 43407563040600722352878079670827180097536 size 157
(0, 3, 6, 12) -> (0, 2, 4, 6)
(0, 6, 7, 14) -> (0, 2, 4, 6)
(0, 6, 12, 14) -> (0, 2, 4, 11)
(1, 3, 6, 12) -> (0, 2, 4, 6)
order 403 prices 10 9 9 caps 160 161 160 marks 1005 664
minimum optional labels 4
```

The threshold is exact for this local host. A general bound on optional labels and the simultaneous hitting problem in a minimum-marked first failure remain open.

## Five optional labels are necessary and sufficient

**Theorem.** A single 461-vertex mixed host has exact safe cap 172. Its prescribed output and every legal repair using at most four distinct optional exterior labels have cap 173. This includes every adjacency pattern and arbitrarily many incidences per label. Every independent guard of any size fails, and every universal Guard §1 quartet assignment fails even after redesigning the rows. Both a five-label cap repair and the fixed adaptive rows below give exact cap 172. The adaptive output has 980 marked edges, down from 1343.

We keep the same comparison class throughout. The graph on $D$, the site graph $F$, and the mandatory contacts stay fixed. Count every distinct exterior point used in added incidences, including a point already prescribed elsewhere. The previous 403-vertex host admits a four-label repair, so we use a new instance of the replacement rule.

### Blocks and certificate

Keep the entire host construction of **Three optional labels**, replacing the same blocks as in **Four optional labels**. The following data specify the new blocks completely. Steps mean both signs modulo the order.

| Role | Copies | Order | Steps | Maximum safe size | Maximizers |
|---|---:|---:|---|---:|---:|
| Attached at $a$ and $L$ | 6 | 22 | 5, 6, 8, 9, 10 | 10 | 363 |
| Through individual points of $Z,Z'$ | 22 | 13 | 4, 6 | 4 | 39 |

In each attached block take $c=\{0,4\}$ and $d=\{9,12,16\}$. These are disjoint independent sets. As above, $c_a,d_a$ belong to the hub block, and $c_L,d_L$ denote unions over the other five attached blocks. In each order-13 block the centre is residue zero. The two kinds of internal edges are respectively all marked and all bare, both within their own blocks and in the full host.

The decisive local checks are as follows.

* In each block every four points miss some maximizer. Every independent set, regardless of size, also misses some maximizer.
* Every maximizer of an attached block meets $c\cup d$.

[five.py](five.py) supplies the data to [threshold.py](threshold.py). For each actual block the checker compares every internal edge's support before and after attachment. It extracts the ordered adjacency matrix and reuses a local calculation only for an identical matrix and threshold. Starting with the empty set, it processes the vertices in order, keeping each existing set and also its extension if safe. This is exhaustive because safety with fixed marks is hereditary. All tests use the entire block for marks, including vertices yet to be processed. The checker takes every largest set, verifies the table counts and finds a disjoint maximizer for each of the $\binom{22}{4}=7315$ or $\binom{13}{4}=715$ four-subsets. Smaller sets extend to four. All independent sets occur among the safe sets and are tested separately. Finally the checker maps each maximizer back to the actual block and verifies the designated intersection in every attached copy.

The order is $43+6\cdot22+22\cdot13=461$. The replay checks clique exclusion, the ordinary coverage hypotheses, the same minimum prices $10,9,9$ and the same row unions. In particular $|D|=446$, $|R|=441$, $T=Q$, $J=\varnothing$, $up$ is bare and the arms admit no enlargement.

### Exact cap and simultaneous obstruction

Use the partition proof of the four-label example with $s=10,t=4$. The six bounds off the hub are $65,7,1,1,10,88$, summing to 172. In the first part the five attached blocks allow 50. Selecting any of $L\cup\{z\}$ with both $B$ shores represented excludes $c_L\cup d_L$ by triangles, losing at least one per block. Otherwise the same bare joins and $xl$ tips give the bound as before. Exceeding the sum with the hub would force equality everywhere, hence $y,w$ and the hub together. Their triangles exclude $c_a\cup d_a$, contradicting equality in the hub block.

Choose $E$ consisting of $B\cup H$ and one arbitrary maximizer in each block. Its size is $21+60+88=169$. The choices are independent of one another. Edges from $B$ to the designated points are supported by $z$, and edges between centres are supported by $Q$ or $A$. The witnesses are absent. The replay checks on the entire union that every ambient marked edge remains supported in $D$, every bare edge is internal to a block and every triangle is internal to a block. Thus all $363^6 39^{22}$ choices are intrinsically safe. Returning $y,l,v$ proves input equality.

Now fix any legal rows with at most four optional labels. In each block choose a maximizer missing the restriction of those labels. This works equally for an arbitrary independent guard. The only selected points outside the blocks are in $B\cup H$. Each exceptional site has a neighbour in both mandatory site groups for $B,H$, so those points cannot be added there. This same $E$ therefore accepts **all four** exceptional lists, giving 173. The ordinary assignment and the free triple give the matching upper bound. The argument covers all placements without any restriction on how the added incidences are distributed.

### Two attaining repairs

For cap preservation alone, put $c_a$ at 6 and $d_a$ at both 0 and 3. These are five distinct labels in eight incidences. Every exceptional list excludes all five from its compatible exterior. A selection of size 169 would attain the input cap with $y,l,v$ without the hub, forcing ten points in the hub block. That contradicts the designated intersection. The lower bound above makes this five-label repair optimal.

For adaptive coverage, keep those additions and use the further contacts in the three-label table with the present $c_L,d_L$. Fix all rows before selecting sites. The full unions give the following payments.

| Sites | Payment |
|---|---|
| 0,3,6,12 | $x,y,w,a$ |
| 0,6,7,14 | $x,y,w,a$ |
| 0,6,12,14 | $x,y,w,11$ |
| 1,3,6,12 | $x,y,w,a$ |

The hub lists cover both designated hub sets and three colours of $Z$. The third list covers both designated sets at $L$ and three colours of $Z'$. Label 11 has its remaining contacts in $B$ marked via $l$. The replay checks all three tests, legality and the recomputed output marks. For equality in both repairs choose $E$ avoiding $d_L$ and all centres. This requires avoiding at most three labels per block. Sites 12, 13 and 14 then give 172.

For every legal redesign, the same compulsory exclusions of $p,B,H$ limit a root-only payment to three. Every other deleted label sees all of $Z$ or all of $Z'$. List 2 has two mandatory $A$ rows that cannot touch $Z'$, while list 3 has two mandatory $Q$ rows that cannot touch $Z$. In each case two independent rows cannot cover the remaining supported link by the Mycielski argument, also checked exhaustively. Hence list 2 requires a top in $Y\cup\{a\}$ and list 3 requires one in $L$, with the opposite types excluded. This rules out a common quartet even for the separate full unions.

### Replay and scope

Run `python -B five.py` here, with assertions enabled and the same pinned dependencies. The local search and graph checks support the partition and transfer proofs above. No new Lean result is claimed.

```text
traces 230600956736520158969101337228209122190565088220089 size 169
(0, 3, 6, 12) -> (0, 2, 4, 6)
(0, 6, 7, 14) -> (0, 2, 4, 6)
(0, 6, 12, 14) -> (0, 2, 4, 11)
(1, 3, 6, 12) -> (0, 2, 4, 6)
order 461 prices 10 9 9 caps 172 173 172 marks 1343 980
minimum optional labels 5
```

The minimum is specific to this local host and template. Whether the number of optional labels required can grow without bound, and how to hit the tight selections in a minimum-marked first failure, remain open.

## Six optional labels are necessary and sufficient

**Theorem.** One mixed host of order 863 has safe cap 296. The prescribed output and every legal repair using at most five distinct optional labels have cap 297. This includes all adjacency patterns and unlimited repetitions at different sites. Every independent guard, regardless of size, also fails. Guard §1 admits no universal quartet for any legal assignment. The list-dependent repair has cap 296 and reduces the marked-edge count from 1969 to 1584. For cap preservation alone, the minimum is **six distinct labels and seven added incidences**, attained together.

We keep the ordered mixed rows, $G[D]$, the fifteen-site graph $F$ and every mandatory contact. An optional label is any exterior point used in an added incidence, including a point prescribed elsewhere. The 461-vertex example has a five-label repair. Here we replace its blocks to obtain all the stated properties on one graph.

### Construction and local checks

Use the host construction of **Three optional labels** above with the following substitutions. Steps denote both signs modulo the indicated order.

| Block | Copies | Order | Cyclic steps | Safe cap | Maximizers |
|---|---:|---:|---|---:|---:|
| Attached at $a$ and $L$ | 6 | 34 | 6, 7, 8, 10, 12, 13 | 16 | 6460 |
| Through individual points of $Z,Z'$ | 22 | 28 | 7, 12, 13 | 8 | 210 |

In each attached block use $c=\{7,21,22,24,26\}$ and $d=\{0\}$. Both are independent. Their union induces a star centred at zero. In the hub block join $c_a,d_a$ to $a$ and separately to $y,w$ respectively. In each of the other five join both sets to $L\cup\{z\}$ and separately to $B_1,B_2$ respectively. Use $c_L,d_L$ for their respective unions. In each order-28 block use its centre in $Z$ or $Z'$ as residue zero.

The order is $43+6\cdot34+22\cdot28=863$. The checker audits clique exclusion, the ordinary coverage tests and minimum ambient prices $10,9,9$. The same chosen row unions have sizes 15 and 20, giving $|D|=848$ and $|R|=843$. Here $T=Q$, $J$ is empty, $up$ is bare and the two arm sets are forced.

The two block types satisfy the following local facts.

* Every set of at most five points misses some maximum safe set. The same holds for every independent set of any size.
* Every maximum safe set in an attached block meets $c\cup d$.
* Internal edges of attached blocks are marked, and those of the other blocks are bare. Their status agrees inside the block and in the whole host.

**Exhaustive certificate.** [six.py](six.py) supplies the data to [threshold.py](threshold.py). The checker reads back the ordered adjacency matrix of every block, checks internal and ambient support edge by edge, and reuses local calculations only for identical matrices and parameters. The routine `cyclic_maxima` verifies that shifting all labels by one preserves adjacency. Hence every nonempty set has a translate containing zero, and block safety is invariant under translation.

For each stated cap $k$, enumerate safe sets of size $k$ through zero in increasing order. The candidate pool consists of later points individually safe to append. Initially remove zero and its bare neighbours. When appending $i$, discard its bare neighbours and every common neighbour of $i$ and an already chosen neighbour of $i$. This removes precisely the newly forbidden pairs and triangles. The loop branches on each possible next point until too few remain. A nonempty pool at size $k$ would exhibit a larger safe set, and conversely the first $k$ points of any larger safe set through zero would leave such a pool. The checker requires all terminal pools at size $k$ to be empty and at least one attaining set. It takes all rotations, deduplicates and directly checks safety and the two counts in the table.

For each point store the indices of all maximizers avoiding it. Intersect these index sets for every five-subset containing zero, giving $\binom{33}{4}=40920$ and $\binom{27}{4}=17550$ tests. Every intersection must be nonempty. Smaller sets extend to five. A separate recursion visits every independent set through zero by removing neighbours of each selected point and testing the intersection at every node. Translation covers all remaining cases. Finally the checker maps all maximizers back to each attached copy and tests the designated intersection there.

### Input cap and the obstruction for each individual list

Apply the disjoint partition proof of the four-label example with $s=16,t=8$. Off the hub the bounds sum to
$$
 (15+5\cdot16)+7+1+1+16+22\cdot8=296.
$$
In the first part the five attached blocks allow 80. With $B$ absent or only one shore present, the remaining contribution is at most 13. With both shores present, $A,Y$ are excluded and $B,x,l$ contribute at most 15. Any point of $L\cup\{z\}$ then excludes $c_L,d_L$ by triangles, losing at least five over the five blocks to pay for those extra points. The next three bounds use the bare $H_0,Q$ join, the $vw$ tips, bare $up$ and the singleton $y$. Exceeding the sum with the hub requires equality everywhere. This forces $y$ and one of $v,w$. The hub rules out $v$ with $y$, so $w$ is taken. The resulting hub triangles exclude $c_a,d_a$, contradicting equality in the hub block.

Let $E$ contain $B\cup H$ and any one maximizer in each block. This gives $21+96+176=293$ points. The joins to $B$ have support at $z$, and the edges between centres have support in $Q$ or $A$. All these witnesses are omitted. The checker inspects the whole union of possible choices, verifying that no marked edge loses its last witness on $D$ and every bare pair or triangle in the union lies inside an individual block. Thus all $6460^6 210^{22}$ choices are intrinsically safe. Adjoining $y,l,v$ attains 296.

Fix even **one** exceptional list $I$ and consider just the optional labels used at its sites. If there are at most five, choose the local maximizer in each block to avoid its share of those labels. The same choice is possible if the labels form any independent set. The fixed part $B\cup H$ cannot appear at any site in $I$, since each has neighbours in both mandatory groups. The remaining exterior points outside the blocks are omitted. Hence $E$ combines with $I$ to attain 297. The ordinary payments and the free triple give the matching upper bound. For a global choice of at most five labels or a single independent guard, the same $E$ can avoid the full choice and work with every exceptional list.

It follows that every exceptional list must see at least six distinct optional labels in a successful cap repair. If there were just six added incidences globally, each of them would have to be on every list. Their common site set is $\{6\}$. All six labels would therefore belong to one independent row, which the preceding obstruction also excludes. This proves the seven-incidence lower bound.

### Attainment and adaptive payments

Put $c_a$ at site 6 and $d_a$ at both 0 and 3. These are six labels in seven incidences. Every exceptional list forces the compatible exterior to miss all six. If such an exterior had size 293, adjoining $y,l,v$ would attain 296 without the hub. The partition would force 16 points in the hub block, contradicting the designated intersection. This proves both minima for cap preservation.

For adaptive coverage keep those additions and also put $a_3\cup a'_1\cup c_L$ at 0, $a_4$ at 1 and 7, $a_2$ at 3, $a_1$ at 6, $a'_2\cup d_L$ at 12 and $a'_3$ at 14. Here the colours are the original ones on $Z,Z'$. Fix all rows once.

| Sites | Payment |
|---|---|
| 0,3,6,12 | $x,y,w,a$ |
| 0,6,7,14 | $x,y,w,a$ |
| 0,6,12,14 | $x,y,w,11$ |
| 1,3,6,12 | $x,y,w,a$ |

The hub lists cover the designated hub contacts and three colours of $Z$. The third list covers the designated $L$ contacts and three colours of $Z'$. Label 11 has its remaining contacts in $B$ marked via $l$. The checker verifies the three coverage tests with each full union, legality and recomputed marks. For equality in both repaired outputs choose $E$ avoiding $d_L$ and all centres, requiring just one omission per affected block. Sites 12, 13 and 14 then attain 296 with $E$.

For every legal redesign, missing $p,B,H$ in the guards limits root-only payments to three. All other deleted labels see an entire supported $Z$ or $Z'$. List 2 has two mandatory $A$ rows that cannot touch $Z'$, and list 3 has two mandatory $Q$ rows that cannot touch $Z$. The two remaining independent rows cannot cover the respective edges, by the Mycielski proof and the replayed two-row exclusion. Thus list 2 needs a top from $Y\cup\{a\}$ and list 3 needs one from $L$, with the other type excluded. Even a common quartet tested separately against all four unions is impossible.

### Replay and scope

Run `python -B six.py` in this directory with the same pinned dependencies. The partition proof and the quantifier over placements are paper arguments supported by the deterministic checks. No new Lean result is claimed.

```text
traces 89170169487909093072237831253363455150997791360000000000000000000000000000 size 293
(0, 3, 6, 12) -> (0, 2, 4, 6)
(0, 6, 7, 14) -> (0, 2, 4, 6)
(0, 6, 12, 14) -> (0, 2, 4, 11)
(1, 3, 6, 12) -> (0, 2, 4, 6)
order 863 prices 10 9 9 caps 296 297 296 marks 1969 1584
minimum optional labels 6
```

This proves an exact threshold for this local host and template. The existence of an unbounded sequence of thresholds and the simultaneous hitting problem in a minimum-marked first failure remain open.
