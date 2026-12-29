# Three deletions can cost arbitrarily many old pairs

**Theorem.** For every integer $h\ge1$ there is a finite noncolourable $K_4$-free host of exact safe cap $C$ with three mutually nonadjacent roots such that the following hold.

* Every execution of the adaptive algorithm deletes precisely the three roots, then stops.
* Every good signing on the resulting labels has the full two-pentagon formula at each root, up to inversion. There are no other marked neighbours there.
* On **each side of every such signing** two adjacent new vertices work with no edits. No triple works within $h$ changes of old unordered pairs, allowing insertions, erasures, mixtures, all rows reselected and all new edges free. A common finite witness uses $r$ erasures and preserves the displayed pair.

Take $a=40000h$, $r=\sum_{j=0}^a\binom{3a+1}{j}$ and $C=rm$ for every sufficiently large $m$ after the finite choices below. Thus the lower bound also grows at least proportionally to $\log r$ along this sequence. The construction is large even at small budgets.

**What changes from [Eight](../48-synthesis/Eight.md).** Keep the unweighted outer classes, all $r$ layers, all $S$ contacts to $W$ and the star. Use two kinds of layer of identical capacity. A subset $F\subseteq S$ carries the original selector layers sharing the core. At each remaining index use a disjoint union of odd cycles. Every maximum support avoiding 0 uses a selector, and many use just one. This allows a response in that selector to use core points without sacrificing a point in another layer.

With **all** layers as in Eight, the same index graphs have $\mu\to\infty$ and **price zero**. [Repairs](Repairs.md) proves this, the $2\mu$ bound, the precise test for sharing representatives, a converse for damage up to a quadratic bound and the results on replacements. [Hamming](Hamming.md) proves the index results including the equality case needed to cover every maximum support. These are paper proofs.

## 1. What has to be defeated

Mark precisely the host edges in triangles. The others are bare. A safe set contains neither a triangle nor a bare edge. Freeze the markings during deletion. A good signing of surviving marked edges splits every surviving triangle. Each side $H$ keeps its sign and all surviving bare edges. It is triangle-free and its independent sets are ambient-safe.

Count $|E(H)\mathbin\triangle E(K)|$ on old labels only. For a proposed final old graph $K$, new graph $L$ and old neighbourhoods $A_u$ of the three sites, require both graphs triangle-free, the rows independent in $K$ and adjacent sites to have disjoint rows. Require also
$$
 |I|+\alpha\left(K-\bigcup_{u\in I}A_u\right)\le C
 \qquad(I\text{ independent in }L).
$$
These conditions are exact by splitting triangles and independent sets between the two parts, as in [47, Assembly](https://github.com/Drefetr/open-math-agents/blob/60548606f9a36fb06b48ee57ce06d75a68ba2df0/RamseyRelative/Parallel/47-lean/Assembly.lean). In particular $I=\varnothing$ tests $K$ itself. Each row must hit every independent $C$-set (top), and two nonadjacent sites must together hit every independent $(C-1)$-set (near) in that same $K$. The upper bounds check arbitrary independent sets including lower traces. No intermediate condition is imposed.

## 2. Index data

Let $J$ be triangle-free, regular of degree $r=\alpha(J)\ge2$, with diameter two. Write $S=N_J(0)$. Its independent $r$-sets are supports. Write $\mathcal A$ for those avoiding 0 and $\mathcal B$ for those containing 0. All members of $\mathcal A$ meet $S$ by maximality. Write $E(X)=E(J[X])$, $e(X)=|E(X)|$. Put
$$
 \mu=\min\{|E(X)\cup E(Y)|: X,Y\text{ each hit }\mathcal A,
                            X\cup Y\text{ hits }\mathcal B\}.
$$
Repetitions are allowed. For $0\le h<r$ the second test of Eight fails exactly when $\mu\le h$, since the union budget bounds each individual budget. Taking $S$ and $S\cup\{0\}$ gives $\mu\le r$.

Use the following sufficient conditions, with $1\le h<r$.

1. $\mu>h$.
2. $F\subseteq S$ hits $\mathcal A$. For every $D\subseteq V(J)$ of size at most $2h$ some $t\in\mathcal A$ avoids $D$ and has $|t\cap F|=1$.

[Hamming §§2–5](Hamming.md) supplies both, with $4h$ in place of $2h$, on the threshold product of $3a+1$ edges with threshold $2a+1$. Its supports are precisely the radius-$a$ balls. $F$ is obtained by thinning only the weight-$(2a+1)$ level of $S$. Sections 3–4 and the class-based upper bounds work for any $F$ hitting $\mathcal A$, even when both projection tests fail. In particular $F=S$ gives the original construction.

## 3. Host and layers

Here are the inputs from [Eight §§3–4](../48-synthesis/Eight.md) and the modification. Put $g=r-1$.

**Core.** Give the three roots identical links on two pentagons sharing only a hub. From the hub their signs are $01010$ and $10101$. A sign-$i$ edge forbids both endpoint spokes getting $i$. On the first cycle hub value 0 propagates around to a contradiction, and on the other value 1 does so. The other hub value on each cycle extends by alternation along the path away from the hub. Removing any one clause breaks that cycle into paths from the hub with freely extendible ends, leaving the other cycle satisfiable. Thus all ten clauses are necessary, five per sign. The same proof works for three disjoint links.

Use the separated positive and negative signal senders of [Forced §1](../../DegreeThree/Forced.md) to force each distinct rim edge relative to one fresh reference edge, with $g$ separate senders per requirement. Use distance at least four, private interiors and no additional root contacts in this core. Remove forcing edges in no triangle. Each signal survives since otherwise flipping it alone would preserve a good signing of its sender. Cliques involving private vertices lie in their own sender by separation. The links are triangle-free, so the core $Q$ is $K_4$-free. Write $q=|Q|$, $\ell$ for its triangle count and $M$ for its nonroots. The prescribed colours extend on $M$. Conversely every good signing there forces them up to inversion. Flipping just a rim signal must break a triangle in each of its senders, giving $g$ distinct centres with both legs opposite to the rim edge. Any one root with $M$ already precludes a good signing.

**Selector at each $i\in F$.** Use fresh private vertices $Y_i$ and shared $Q$. We recall the construction to specify the response and cover properties.

* Give every $v\in Q$ a marker $p_v$ seeing it. Use a full binary tree with one leaf per core triangle. Each leaf sees its triangle's three markers. Each internal node gives an adjacent pair, each end seeing all the leaves of the corresponding child subtree. These private vertices form $T$. With $j>0$ chosen leaves, $j-1$ branching nodes lose both ends, and at least one core-marker pair is empty by any chosen triangle leaf and safety. Without leaves use one per pair. Thus $Q\cup T$ has safe cap at most $q+\ell-1$. For triangle $H'$ use its leaf, a compatible end per internal pair and all markers outside $H'$ to form $D_{H'}$ of size $q+\ell-3$. In $D_{H'}\cup H'$ only the triangle edges occur.
* Make singleton coordinates on $T$ except for the three root markers which share the final coordinate. Write $O$ for the ordered coordinates and $T_P$ for the union of parts in $P\subseteq O$. Add $b>|T|+12q+10$ independent extras per coordinate to form groups with the original parts. Put $c=b|O|+q+\ell-1$. For each proper $P$ add an independent set $Z_P$ of size $c-b|P|-\alpha(T_P)$. Assign one point to each core vertex, then divide the surplus evenly up to rounding among the roots. This gives at least $3q$ extra per root. Each assigned point sees its vertex $v$ and the group at the first omitted coordinate except for $p_v$ if present.
* At each coordinate use a complete bipartite switch with shores 0 and 1 of size $l$ larger than all nonswitch vertices of this layer including $Q$ combined. The group sees shore 0 there. Each $Z_P$ sees the shore opposite the membership bit of $P$ at every coordinate. These are all edges. The lists at the first omission are opposite, the marker exception prevents triangles with $v$, and the new edges are bare.

Put $k=l|O|+c$. A safe set in $Y_i\cup Q$ has size at most $k$. An unused switch suffices by size. Otherwise the chosen shores define a pattern $P$. Only groups in $P$ and the corresponding $Z_P$ can contribute besides the switches and core. For the full pattern use the selector count. For proper $P$ use $b|P|+\alpha(T_P)$ for groups and match core points to their assigned points to bound the rest by $|Z_P|$.

Every private point belongs to a private host-independent cover of size $k$ containing a neighbour of every core point. Take full chosen shores. In the full pattern take all markers, extras and one per internal pair. In a proper pattern take all available extras, a maximum in $T_P$ and all of $Z_P$. Single-coordinate patterns cover individual group points, the full and empty patterns cover both shore choices and each proper pattern covers its own assigned set. Include the full cover among the prescriptions.

Two consequences will be used on a side.

* **Response.** For any independent row restricted to $Y_i\cup M$, find an independent $k$-set disjoint from it there. Changes inside $M$ are allowed provided the rim edges retain their side status. Choose the opposite of a touched shore, and at untouched switches bit one just when the group is missed. This avoids the row on the chosen shores and available groups. In the full pattern fix a root $u$. Some opposite rim edge $xy$ has both ends outside the row, since otherwise giving the row's link points the side sign and the others the other sign solves the formula. Use $D_{uxy}$ with $x,y$, extras and chosen shores. In a proper pattern the only possible conflict in the private cover is in $Z_P$. A touched switch excludes such conflict. Otherwise the first omitted group was hit, so conflict requires the only hit there to be a marker $p_v$ and the conflicting points to be assigned to $v$. For a nonroot replace its unique such point by $v$, absent from the row and compatible since its marker is omitted. For a root only the last group was omitted. Use the full response at that root, since all extras and every other root marker were missed and no switch was touched.
* **Link witness.** For a present rim edge $xy$ and any one of its opposite centres $z$, take the full pattern with $D_{xyz}$, all extras, chosen shores and $x,y,z$. This gives $k+1$ points with sole side edge $xy$.

**Cycle layer at each $i\in S\setminus F$.** Use $k/2$ disjoint 5-cycles if $k$ is even, or one 7-cycle and $(k-3)/2$ disjoint 5-cycles otherwise. There are no contacts to $Q$. The cap is $k$, every point belongs to a private independent $k$-cover, and every independent row has a disjoint private independent $k$-set. In each cycle of length $d=5,7$ extend to a maximal independent set. It dominates the cycle, so its size is at least $\lceil d/3\rceil=\lfloor d/2\rfloor$. Rotate by one for a disjoint maximum. This response uses no core point. No contact to the core is assumed for the covers in these layers.

## 4. Outer count, exact cap and actual route

Use $W$ of size $w=gq$ with $g$ private markers seeing each core vertex. Write
$$
 H_* = q+w+\sum_{i\in S}|Y_i|,\qquad B_* = H_*+4r+10 .
$$
There are no edges between private layers. Use independent classes of sizes $m-w-1$ at 0, $m-k$ on $S$ and $m$ elsewhere. Join classes completely on edges of $J$. Every $S$ class sees all of $W$. A point of $U_j$ sees one prescribed private cover per layer $i\in S\cap N_J(j)$. Use every tuple of choices at least $B_*$ times, filling surplus by repetitions. In particular, if $d_j$ counts the tuples including an empty tuple when appropriate and $c_j$ is the class deficit from $m$, take
$$
 m\ge \max_j (c_j+B_* d_j).
$$
All lists are finite. These bounds allow even the erasures using two large rows in [Repairs](Repairs.md). No class sees $Q$. Adjacent classes cannot see the same layer or both see $W$, by triangle-freeness of $J$. Each prescription is independent. All additions are bare. Thus the host remains $K_4$-free, the links are full and its marked edges are confined to $Q$.

**Count.** A safe selection of size at least $C-2$ has exactly $r$ classes on a support $t$, since $(r-1)m+H_*<C-2$. The total number $b_t$ of omissions from represented classes is at most $H_*+2$. Every $i\in S\setminus t$ has a neighbour in $t$ by maximality. Repetition excludes all of its layer. The bounds are

| Support | Maximum size |
|---|---|
| $t\in\mathcal A$ | $C-b_t$ |
| $t\in\mathcal B$ | $C-1-b_t$ |

For $\mathcal A$, $W$ is excluded. Sum the $k$ bounds over $S\cap t$, counting the core $|F\cap t|\ge1$ times. For $\mathcal B$ all layers are excluded and matching $Q$ to $W$ bounds their sum by $w$. Taking every class of any $t\in\mathcal A$ together with one private cover per represented layer gives a host-independent $C$-set. The safe cap is exact. The same counts hold for independent sets on either original side. In particular two disjoint rows of one point each per $S$ class are independent and each hits all tops. Join their two new vertices. This proves the pair premise.

**Execution.** Use [Trace19, route_suffix](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean) with the original marking. Each remaining root is live by minimizing a noncolourable witness within that root and $M$, since $M$ is colourable. Witnesses use only marked edges so no vertex outside $Q$ is live. For marked degree $M'$ into the live set and bare degree $B'$ into the remaining set, the first trial maximizes $2M'+4B'$. The adaptive score is $2(C-8-B')-3(M'-8)$, so minimizing it maximizes $3M'+2B'$. These follow from [Baseline](../../../Cap18Research/Lean134/sources/Baseline.lean) and [AdaptiveCap](../../../Cap18Research/Lean134/sources/AdaptiveCap.lean).

Here $M'\le q-1$. All core vertices have the same contributions from $W$, none from classes or cycle layers, and the same marker and base assignments in each selector. There is at least one selector. The surplus gives every root more than $3(q-1)$ extra bare contacts compared with any nonroot, and all remain. Both choices therefore select roots for every tie. With at least two roots the first trial fails and consumes no deletion. The adaptive choice deletes one and leaves another witness. At the last root the first trial succeeds and the algorithm stops, since only $M$ remains in the core. There are two nonterminal steps and one terminal payment. The live witness supplies the trace floors for any valid witness lower bounds as in `trace_floor`. The assertion concerns executions of this stopping algorithm.

## 5. Lower bound for the two kinds of layer

Assume the two conditions of §2. Fix any terminal signing, one side, and any final triangle-free $K$ of cap at most $C$ within $h$ edits. An inserted nonedge with at least $g\ge h$ distinct common neighbours in the side would require that many separate erasures in addition to the insertion, since its old two-edge paths are edge-disjoint. The following nonedges are therefore protected.

* Within one class or across nonadjacent classes use a common adjacent class. For $U_j$ and $Y_i$ with $j=i$ or $ji$ a nonedge use a common adjacent class prescribing a cover through the private point. For distinct layers use simultaneous prescriptions at $U_0$.
* Within $W$ and from $W$ to any class on a support through 0 use common neighbours in $S$ classes. For $U_s$ with $s\in S$ and any $v\in M$ use its $g$ markers in $W$.
* For an opposite rim edge use its $g$ sender centres.

Let $D_1$ contain the indices with a toggle within $Y_i$ or between $Y_i$ and $M$, **including the cycle layers**. Let $Z$ contain indices of insertions from $U_j$ to $M$, necessarily outside $S$. These are disjoint edit costs.

**Present rim edges stay.** Suppose $xy$ were erased in $M$. By §2 take a support in $\mathcal A$ avoiding $D_1\cup Z$ with precisely one selector. Use its whole classes and the selector's link witness. At most $h-1$ insertions remain, so choose one of the $g$ centres with neither leg inserted. Use private independent $k$-sets in the represented cycle layers. All layers used are intact internally and to $M$, including the absence of core contacts in those cycle layers. The classes avoid $Z$, and protections handle every other cross pair. This gives an independent set of size $C+1$, a contradiction.

**Project every row.** Let a $K$-independent row hitting all tops meet class indices $R$. Enlarge $R$ to $X$ by adding each $i\in S\setminus R$ for which every $j\in R\cap N_J(i)$ has lost at least one $U_j$ to $Y_i$ edge. The empty list qualifies. Each edge of $E(X)$ costs a separate erasure. Within $R$ use row independence, and for an added index use the defining erasure. Added indices are mutually nonadjacent. Across any number of rows the union of index edge sets still costs at most $h$, since an erasure pays for only one index pair.

If $t\in\mathcal A$ misses $X$, take its whole classes. For each $i\in S\cap t$ there is a neighbouring $j\in R$ with no loss to $Y_i$. Choose a row point in $U_j$. Its prescribed cover misses the row and is still independent since it lies in that point's $K$-neighbourhood. Protection allows all these covers with the classes, giving a missed top. Thus $X$ hits $\mathcal A$. For each $j\in x=X\setminus S$ the support $N_J(j)$ avoids 0 and must meet $X$, so $|x|\le2e(X)$.

**A row cannot meet $W$.** Otherwise it pays at least $|R\cap S|$ more erasures to $W$, separate from the projection and from $D_1,Z$. Hence
$$
 |R\cup D_1\cup Z|\le 2e(X)+|R\cap S|+|D_1|+|Z|\le 2h .
$$
Use a support in $\mathcal A$ avoiding this union with exactly one selector. Its entire classes miss the row. In that selector use the disjoint response, valid since all rim statuses survived. In each represented cycle layer take the disjoint rotated maximum. These layers have no edges to $M$ even after edits because their indices avoid $D_1$. The classes avoid $Z$. The other cross pairs are protected. This is again a missed top. The estimate does not charge a cycle cover for seeing a core point.

**Two rows on one graph.** For any two rows, $\mu>h$ gives a support through 0 missing both projections. Its whole classes with all of $W$ are a protected independent near of size $C-1$ missing both rows. Their sites must be adjacent. Three candidate sites would force a triangle, regardless of repetitions, sign, choices of rows or new edges. This rules out the triple. The $r$-edge star of [Repairs §1](Repairs.md) supplies the upper witness, completing the theorem.

## 6. Limits and hand-off to synthesis

Carry forward the two conditions of §2 with the layer distinction of §3. The cycle layers supply covers for projection, repetition, common neighbours and private responses. **They do not supply neighbours of core points.** The separate lower proof of [Repairs §4](Repairs.md) charging every insertion against all neighbouring layers is for the original case $F=S$ only. The new proof instead avoids all damaged layers simultaneously. In the original construction price diverges precisely when both $\mu$ and the damage minimum $\delta$ of Repairs diverge. The first open implication there is whether any sequence of admissible indices has both minima tending to infinity. The present product achieves only the first with the original layers. The exact prices of the large modified examples are also open.

The theorem answers the side-price question at fixed debt three. The identical-link choice even has signing deletion distance one. Delete a common link vertex, restrict a terminal signing and extend each root separately by clause removability. No triangle meets two roots. Every actual adaptive execution still has three deletions. For these hosts the star itself proves the unrestricted full-order comparison. Neither the unrestricted Ramsey-relative bridge nor any claim of minimum marked count follows from a lower bound for editing a side.

## 7. Reproduction and status

Refreshed `research/rr-48-synthesis` at `ef91ca1297a9101534ebece183f110f9645d2282`, identical to the requested reference. No relevant changes. The assigned branch `research/rr-56-escape` was absent. Work started at that commit in an isolated sparse checkout. The GitHub connector supplied the readings at the base and the individual pins after an initial TLS failure. Git transport with the environment CA bundle supplied the checkout. The initial source tree was `d9b7f58899068a8bb8d9c24ce887d0602c339394`.

| Reading besides the base synthesis, Trace19 and its score definitions | Commit |
|---|---|
| 41, README §§3–6 | `736e4dd701197677d71b6e7b4c063487752edb1f` |
| 43, README §§1–5 | `4c07b64aa2b3f0b05aafe5ab630c614d38f8db34` |
| 44, Links §§1–2 | `83df292fb125e48f99f0a7de09a2853d9714146d` |
| 47, README and Assembly | `60548606f9a36fb06b48ee57ce06d75a68ba2df0` |

**Paper versus computation.** No new Lean theorem is claimed. The exact rank decomposition was kernel-checked in 47. The new existence and repair proofs are mathematical arguments, independent of the finite controls. The negative finite checks below have exhaustive replays. No solver is used.

From the repository root with Bash, GNU coreutils, Python 3.12.16 and g++ 14.2.0, run

~~~bash
timeout 520s bash RamseyRelative/Parallel/56-escape/replay.sh
~~~

The wrapper uses 1 GiB virtual memory, 30 seconds each for local Python generation and verification, then the pinned 35 replay with limits 60 seconds for compilation and 120 and 240 seconds for its two checks. Missing output, differences or any timeout leave that check unverified. Builds stay temporary.

* **13 indices.** [generate13.py](generate13.py) enumerates sorted prefixes with at most three edges for steps $\pm1,\pm5$. [Hits13.txt](Hits13.txt) records the hit mask, cost, and mask of missed $\mathcal B$ supports in lexicographic tuple order, bit zero first. [check.py](check.py) independently builds all 8,192 subsets by integer masks and uses differences $1,5,8,12$. It recovers the complete list of 79 hits, checks all 407 affordable unordered pairs including repetitions and 2,030 applicable damage cases, including test (i). Thus $\mu=\delta=p=4$ for the original layers by [Repairs §§1,4](Repairs.md). The two sharing controls are positive constructions on these supports.
* **Seven bits.** As a small check of the layer distinction, take $a=2$. Keep weights 6 and 7 in $F$, and a weight-5 word just if its two zero coordinates lie in the same block of the consecutive partition $3+2+2$. Of 29 layers, 13 are selectors. Of 99 supports avoiding zero, 24 meet exactly one selector. Each pair of indices misses at least four of these 24. Each pair of nonzero indices misses at least six supports through zero. This suffices at $h=1$. An eligible $X$ containing zero would consist of at most two indices, since all its vertices must be incident with an induced edge. For a pair with union cost at most one all outside-$S$ indices are endpoints of that same edge, so a support through zero misses both. The support identification uses Hamming §1. See [Controls.txt](Controls.txt) for both local replays.
* **35 indices.** [projection.sh](../48-synthesis/projection.sh) regenerates and independently checks [Eligible.txt](../48-synthesis/Eligible.txt) with steps $\pm8,\pm12,\pm14,\pm17$. The [first](../48-synthesis/Projection.txt) and [second](../48-synthesis/Verify35.txt) outputs match the pinned transcripts, with 4,568 hits, 176,525 affordable pairs among 10,435,596 unordered pairs, and 8,731,848 damage sets at budget seven. The stronger original tests give $\mu=\delta=p=8$. This check uses the existing unchanged sources and certificates.
