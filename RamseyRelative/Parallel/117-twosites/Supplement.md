# Splitting the crossing tips

This supplement gives a structural repair and a one-edge boundary for a larger restoration class. Use the [README](README.md) notation and [Bare §1](../../JointRepair/Bare.md). Throughout, supports inside $D$ use **all** of $D$. The original graph is $G$, the graph with the sites is $K$, and no edge of $G[D]$ changes. In particular a point omitted from a selection remains available as a witness.

## 1. Let both returns use the same arm

Write $P=\{y,l,v\}$, $F=P\cup\{w\}$. We use that $P$ returns to every ambient-safe exterior selection and $F$ returns whenever that selection misses $H$. Fix $r=u$ or $x$. Suppose $F+r$ is safe and choose **any** safe quartet $W$ outside $D$ containing $r$. The important example is $r=u$, $W=\{a,u,v,l\}$. We intend to return

| Sites | none | first | second | both |
|---|---|---|---|---|
| Return | $P$ | $F$ | $W$ | $F+r$ |

Let $C_r$ consist of the tips in $D-H$ of edges from $r$ to $F$. Assume $C_r$ independent. For instance if the only such crossing with tips is $uy$, this is just the exterior tip set of $uy$ off $H$, independent by clique exclusion. Include its tips in $T$ as well as those in $R$. Split it into
$$
C^- = C_r\setminus N_D(H),\qquad C^+=C_r\cap N_D(H),
$$
where $N_D$ denotes the union of open neighbourhoods in $G[D]$.

**Split theorem.** For nonadjacent sites, existence of *any* two rows giving a four-clique-free graph and the displayed universal returns without discards is equivalent to the following one-row test. Make the first row $H\cup C^-$. Find a second row $V$ satisfying all of these conditions.

1. $G[V]$ is triangle-free and every edge of $G[V]$ is marked in $G$.
2. Let $X$ be the isolated vertices of $G[V]$. Require $C^+\subseteq X$. Also put in $X$ every bare contact in $D$ of a member of $W$ in $G$, and every tip in $D$ of an edge of $W$.
3. Form $M$ from the edges of $G[D]$ having a witness in $D$ and a common neighbour in $W$. For each edge of $M$, either it meets $X$ or both ends belong to $V$.

There is no restriction on edges from $H$ to $B$, or even on the size of $J$. In particular a supported link edge from $J$ to another contact of $r$ enters $M$ exactly as any other such edge. A tip already covered by $H$ for the double return may still matter to the **second singleton**.

**Necessity.** In an arbitrary solution each $h\in H$ needs a bare first spoke, by selecting it with the first site and returning $vw$. Thus no point of $C^+$ can even be in the first row. Each needs a bare second spoke by the double return on that singleton. A triangle in the second row gives a four-clique. An ambient-bare edge copied into the row becomes marked and violates the empty-site return on its two endpoints. The remaining demands in condition 2 follow by singleton tests with the second site. A supported pair in condition 3 can accompany that site unless it hits a bare spoke or completes a site triangle. Its old witness survives regardless of either row. These deductions allow marked spokes on **both** original rows.

**Sufficiency.** The specified first row is independent. The only new marks on old edges come from the second row and are ambient marks by condition 1. Every selected exterior part is therefore ambient-safe. The first two lines follow from the paid rows. With the second site, the selected exterior misses $X$. A selected edge conflicting with a member of $W$ cannot have both ends in $V$, so its output witness must be in $D$ and condition 3 rules it out. Condition 2 handles the remaining conflicts. With both sites the exterior accepts $F$ and individually accepts $r$ by the second-site argument. All tips that could block their union lie in $H\cup C^-\cup C^+$ and are excluded. This proves the equivalence and gives $S(K)\le S(G)-3$.

In particular at a least failure with $\Delta_3(C)\ge13$ this contradicts the smaller-cap order bound as in the README. No same-cap hypothesis is used. For $r=u$ and $u\in W$ even a join cannot realize this table: $p$ needs a bare spoke at each singleton by $vw$ and $up$, whereas a join marks both.

### How to test the remaining row

For independent second rows this is exactly a Boolean formula with at most two literals per clause. Force the points of condition 2, forbid both endpoints of each $D$ edge together, and require at least one endpoint of each $M$ edge. Thus one can decide the independent case by 2-SAT. In particular the two support paths of Guard §2 need no longer start and end at forced points. A crossing tip in $C^-$ has already been paid for.

For completeness the following finite branching criterion is exact even with marked spokes. Start $X$ at the compulsory points of condition 2. Here $X$ denotes points **required** isolated, possibly fewer than the eventual isolated points.

* Reject an edge inside $X$. Until stable, add $N_M(N_D(X))$ to $X$, rechecking independence. Neighbours of required isolated points must be absent, so all their $M$ neighbours must be isolated.
* At stability let $U$ be the endpoints of the $M$ edges missing $X$. Then $U$ misses both $X$ and $N_D(X)$. Try $V=X\cup U$. If condition 1 holds, this works.
* Otherwise take a triangle or ambient-bare edge inside $U$ witnessing failure. Branch once for each of its vertices $b$, adding **all** $N_M(b)$ to $X$ in that branch.

Indeed some $b$ in the offending set must be omitted in any extension, forcing those neighbours isolated. Each branch adds at least one new point by the definition of $U$. Thus all leaves rejecting is an exclusion proof for this table. No polynomial bound is claimed for this last search.

## 2. A sharp obstruction even with adaptive second returns

Here is a separate local test. Allow arbitrary rows, marked spokes, overlap, and either status of the site edge. Require the **first singleton to return $F$**, the second singleton to return any four of the cycle and hub, and both sites to return any five of those seven. The choices may depend on the whole selected exterior. Require no discards. In fact the proof only needs that the first singleton always returns both $v,w$.

Suppose $h\in H$, and there are points $q_1,a_1,b_1$ each adjacent to some member of $H$. Suppose:

* $q_1$ is a tip of both $uy,xl$, and $a_1,b_1$ are nonadjacent tips of $uy,xl$ respectively.
* $q_0$ sees $a_1,b_1$. Each of $h,s_u,s_x$ sees $q_1$. The set $\{h,q_0,s_u,s_x\}$ is intrinsically safe in $D$ and blocks every four of the seven in $G$.

These conditions exclude nonadjacent sites and a marked join. Every $H$ point has a bare first spoke, so $q_1,a_1,b_1$ are absent from the first row. Five of the seven cannot include the hub since the cycle has independence number three. Both $\{q_1\}$ and $\{a_1,b_1\}$ block five cycle roots by the two disjoint forbidden edges. They contain no first contacts, hence no shared contacts even on a marked join. Thus $q_1$ and at least one of $a_1,b_1$ need bare second spokes. All four points in the second bullet must now be absent from the second row. Their intrinsic safety survives any added marks, contradicting the second singleton.

For a **bare join** assume also that there are adjacent $c,d$ in $D$ such that for each $b\in\{q_1,b_1\}$ and $e\in\{c,d\}$ the triple $\{p,b,e\}$ is independent and blocks every four. Require $\{p,q_0,s_x\}$ intrinsically safe and blocking every four, with $s_x$ adjacent to $q_1$ as above. The rows are disjoint, so $p$ is absent from the second row. At least one of $c,d$ lacks a bare second spoke. Using that point in the triples forces both $q_1,b_1$ to have bare second spokes. Hence $q_0,s_x$ are absent from that row, giving the last forbidden selection. This argument never selects both sites.

The obstruction concerns this restoration class. It makes no exclusion claim for changing the first return away from $vw$, using private labels, making exchanges or bounding the cap directly.

## 3. Infinite examples on both sides

Start with [GuardFamily §4](../../JointRepair/GuardFamily.md) for any $t\ge21$. Keep its notation for parts, including the shortened $A_0$. In this paragraph $T$ is the original four-point $Q$. Choose $a_1\in A_1,b_1\in B_1$ and $h\in H_0$. Add $hb_1$. For $k=0,1,2$ take any $k$ points of $T-\{q_0,q_1\}$ as $J$. For each such point remove its contacts with $H_0,y,l$ and add $v,w,s_u$. Thus $Q=T-J$ and $H=H_0\cup J\cup\{p\}$. In particular $J$ has supported contacts with $s_u$ via $z$. This specifies a new input host. All these edges and witnesses stay fixed in the two-site comparison.

**Positive side.** Use the two independent rows
$$
 H\cup A_1,\qquad T\cup\{p,c_a\}\cup A_0\cup A_2.
$$
Indeed there are no edges between $H$ and $A_1$, while among the $A$ parts only $A_1$ contacts $T$. The $uy$ tips off $H$ are $A$ and the points of $Q$ other than $q_0$. Precisely $A_1$ among these misses $N_D(H)$. For $W=\{a,u,v,l\}$, off the second row the hub sees only $d_a$, and the other three see respectively $A_1\cup\{s_u\},H_0,B$. Each list is independent with marked spokes, and $d_a$ misses all three roots. The split theorem applies. In particular $hb_1$ is allowed even when $J$ is empty.

**Negative side.** Add just one edge $j a_1$, choosing $j\in J$ when available, otherwise $j\in H_0-\{h\}$. The new edge is supported by $z$ for $j\in J$ and by $q_0$ otherwise. Now all three compulsory points of §2 see $H$. In the four-point obstruction the only edges are $hq_0$ supported by $b_1$ and $q_0s_u,q_0s_x$ supported by $z$. The latter two prevent $u,x$ individually, and $h$ forbids $vw$. Among $y,v,w,l$ the hub can accompany at most two. For the bare join take $c_a,d_a$ as $c,d$. With $p$ and either of $q_1,b_1$, the root $u$ and both full edges $vw,xl$ are forbidden. Four would require the hub and the alternating triple $x,y,w$, blocked by either small-block contact through $ay$ or $aw$. The triples are independent. Finally $p,q_0,s_x$ block $u,x,vw$ with the only edge $q_0s_x$ supported by $z$. This proves the one-edge change in feasibility for the entire adaptive class of §2.

**Local hypotheses on both sides.** The original two paths through $q_0,q_1$ and their witness $z$ survive. For clique exclusion the new edge $hb_1$ has common neighbours $A_0\cup\{q_0\}$, independent. Each changed $J$ point has neighbourhood $\{x,u,v,w,z,r,s_u\}$ plus possibly $a_1$. The only edges there are $xu,vw$ and the joins from $u,z$ to $s_u$ and the optional $a_1$. For $k=0$ the optional edge $ja_1$ has just $q_0$ as common neighbour. This checks every possible new four-clique.

The root cycle and its hub are unchanged. The three common-tip sets for $ux,yv,wl$ are still $\{a\}\cup T,\{a\}\cup Y,\{a\}\cup L$ respectively. In the exclusive links after removing common tips and the mate, the covering points on the two ends are respectively $(y,l),(u,w),(v,x)$, each with a nonempty star (use $A,B,H_0$ as applicable). Indeed the remaining contacts on each side are independent by the part lists. The extra $p$ at $u$ is isolated in its full link and compulsory separately. All other root spokes are marked, in particular the changed tips retain $ux$ and gain $vw$. Hence the minimum prices stay $10,9,9$ with the same deleted rows apart from the naming of the tips. On $D$ the paid roots individually have independent marked neighbourhoods, the paid pairs have no remaining tips and the only crossing between them is $vw$. On $R$ the same individual property holds for $u,x$ with no $ux$ tip, and the only additional crossings are $uy,xl$. Thus Bare's return assumptions hold. We do not assign the modified hosts the original numerical cap or claim first failure.

## 4. Reproduction

The arguments above are paper proofs. From this directory run `python -B supplement.py` with Python 3.10+ and assertions enabled.

~~~text
21 3 repairs, 3 obstruction checks
24 3 repairs, 3 obstruction checks
32 3 repairs, 3 obstruction checks
~~~

For each size the script builds the six hosts, checks clique exclusion and the minimum rows using the pinned controls, and tests the blocking sets against every four- or five-subset indicated. On the positive side it checks both independent rows and all retained exterior subsets of size at most two for each return. This suffices because a new forbidden pair or triple must use a returned point. The row exclusions are proved in §2, not inferred from a search over sample rows. No Lean compilation or conjectural computation is used.

The next obstruction is to remove the compulsory first return of $vw$ or find an exchange when the obstructing points coexist. The one-edge examples separate universal restoration rules, leaving unrestricted two-site existence open.
