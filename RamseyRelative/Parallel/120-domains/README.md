# 120 · Transport through the common exterior

**Joint arm repair.** [Routing the blockers and changing the tips](Routed.md) assigns distinct blockers on both shores of the same disjoint paths. Section 6 changes both arm bases together. With sole positive pins and no further interfering pin, the forced conflicts must cost at least two old agreements plus one per additional dispute resolved. The unrestricted case remains open.

**Multiple pins.** [Several pins on the same repair](Coupled.md) couples alternating conflicts to incoming even cycles chosen on critical maximum sets. Opposite-end exchanges for distinct pins require two vertex-disjoint alternating paths for every perfect matching. A repeated pin requires a separate path outside the common contact. The general exclusion remains open.

**Beyond the exchange.** [Continuing through private pins](Through.md) lets both full stars change simultaneously at either endpoint of any dispute. Closest signings force two odd walks in a combined link, and actual pins receive minority chains from even cycles. If deleting the private position leaves a bipartite link, two distinct same-sign cycle tests apply there. Section 6 jointly recolours both endpoint stars and forces alternating conflicts on the tips. These give further conditional exclusions.

**Tight exchanges.** [External witnesses at equality](Tight.md) tests each outsider against every minimum cover. For a tight matching, positive witnesses at the reused label must conflict with the fixed part. A return through the same private label along shared positive witness spokes to a second-only endpoint spoke forces two disjoint conflicts there and an odd cycle in the external witness's link. The exclusion remains conditional.

**Simultaneous exchanges.** [Batches](Batches.md) treats disjoint disputed pairs, multiple contacts and walks leaving the smaller domain. At a minimal set of violations a batch of $k$ distinct tips must cost at least $k+1$ old labels. Criticality forces further witnesses outside the exchange when every remaining step ends at the reused label. This gives conditional exclusions. General reuse remains open.

**Beyond the four tips.** [Following the additional dispute](OffTips.md) gives a smaller-domain rank bound and a second directed step on exchanged maximum sets. Under the one-contact condition the new pair cannot be pinned by the reused witness.

**Witness reuse.** The [third supplement](Reuse.md) combines minimal private constraints with exchanges of live selections. Section 5 excludes direct reuse under explicit cap tests and forces an additional disputed pair off the four tips in the foreign-arm case.

**Private terminals.** The [second supplement](PrivateEnds.md) forces disagreement walks to reach private witnesses in both wings. It excludes simultaneous blocking under explicit link or degree conditions, including the incidence bounds 8, 14, 16 and 19.

**Supplement.** [Both signable wings](Wings.md) combines the minority and live-pair tests on one path. It compares independent signings through common tops or directed walks of disagreements between the wings.

**Paper theorem.** In the exceptional bare five-tip case of a minimum-marked first failure, all three order comparisons are equalities. On either signable nine-row remainder every surviving ambient mark keeps a witness. If **any** of the three domains is signable, each arm must pass the following stronger version of the path test, even the arm whose root was deleted.

* In **every** signing of the common exterior, each arm needs a path from its crossing tips in $R$ to those in $T$ with alternating minority edges, starting with either prescribed sign. The minority triangles must lie in the exterior. Consecutive triangles must use different third vertices.
* On a side coming from a signable nine-row remainder one can also demand a path whose even edges occur in extremal selections of the actual restricted side as specified in §4. The [supplement, §2](Wings.md) proves that a single path can satisfy both demands.
* Without signability, both arms must pass a directed path test after the **same** admissible deletion of edges in the two links, for every such deletion (§5). This excludes the joint support arrangement in the linked control as a first failure.

These are necessary conditions. They do not decide unrestricted coexistence. In particular, the first test rules out all signable patterns if even one arm has a common **sole** exterior witness on all its supported edges.

## 1. Exact domains

Use the definitions and first-failure optimization of [111, Bridge §§1,5](../111-synthesis/Bridge.md). Thus the simple graph is $K_4$-free, a safe set avoids triangles and bare edges, marks are edges in triangles, $S(G)\le C$, and $n=M(C)+1$ for $M(i)=R(3,i+1)-1$, $M(0)=0$. Minimize marks globally at this order and cap. Write $\rho$ for rank with the host marks. We use smaller-cap comparison only for order. By [111, LossNine](../111-synthesis/LossNine.md) and [Minority §5](../../JointRepair/Minority.md), $C\ge15$.

Use the conclusions of [MixedRows §§1–3](../../JointRepair/MixedRows.md) at losses $10,9,9$ in cyclic order $x,u,y,v,w,l$ around $a$, with rows $X_i,X_j,X_k$ for $ux,yv,wl$. Assume the exceptional case in [Bare §§1–2](../../JointRepair/Bare.md) with $up$ bare, $p\in H$, and the ten deleting precisely $u,x,y,l,p$ and the five tips of $ux$ including $a$. Put
$$
 D=V\setminus(X_j\cup X_k),\quad H=D\cap T_{vw},\quad T=D\cap T_{ux},
 \quad J=T\cap H,\quad Q=T\setminus J,\quad R=D\setminus(T\cup\{p\}),
$$
where $T_{rs}=N(r)\cap N(s)$. Thus $|T|=4$, $|R|=n-20$. The two nines intersect in $a,v,w$. With $P_j,P_k$ the respective four nonroot labels of each nine other than the hub, the remainders are induced on
$$
 U_j=D\sqcup\{x,l\}\sqcup P_k,\qquad U_k=D\sqcup\{u,y\}\sqcup P_j .
$$
Call the third graph $E=G[D]+h$ with $N(h)=H$. Write $q=C-2$, $s=C-3$.

Each nine deletes both ends, all common tips, all bare contacts and a cover of each remaining link. Hence any ambient-safe selection on its complement accepts the pair. Thus $S(G[U_i])\le\rho(U_i)\le q$ for $i=j,k$. On $D$ the two pairs return separately and the only active crossing is $vw$. Return $y,l,v$ always and also $w$ if $H$ is missed. The new site has only bare spokes since $H$ is independent, so this gives $S(E)\le s$. In particular $\rho(D)\le s$ and $\rho(D\setminus H)\le s-1$.

The actual inequalities are
$$
 M(C)-8=n-9\le M(q),\qquad M(C)-13=n-15+1\le M(s).
$$
The opposite inequalities are the two four-point gains and the three-step gain of 13 used in [103, Pairs §2](https://github.com/Drefetr/open-math-agents/blob/3c293b9f7710ee01f42ce5e93659e3fe4d2c6242/RamseyRelative/Parallel/103-incidence/Pairs.md). Consequently $\Delta_2(C)=8$, $\Delta_3(C)=13$, $M(q)-M(s)=5$, and the orders are $M(q),M(q),M(s)$. The intrinsic caps are exact too, by strict growth and smaller-cap comparison.

For an edge inside $D$, a tip in $D$ keeps it marked everywhere. With no such tip it is bare in $E$, and marked in $U_j$ exactly if it has a tip in $\{x,l\}\cup P_k$, analogously in $U_k$ with $\{u,y\}\cup P_j$. Tips in $a,v,w$ help neither. In fact $l,y$ each have independent contacts in $D$. No old mark is created. These distinctions matter even for edges with two host witnesses.

## 2. Rigidity at the right rank

A signing colours marks with two signs splitting every triangle. Either side keeps its sign and all bare edges. It is triangle-free and its independent sets are intrinsically safe. In each signable $U_i$ both sides have order $M(q)$ and independence at most $q$. Since $q\ge13$ and $M(q+2)=M(q)+8$, [108 §§1–3](https://github.com/Drefetr/open-math-agents/blob/b21e31e471d1c687c4cdd3a1b88537fe13abcd0d/RamseyRelative/Parallel/108-nine/README.md) gives edge criticality, diameter two and a top through each nonedge on **each actual side**.

If an ambient mark is intrinsically bare, erase it from one side. The independent $(q+1)$-set supplied by criticality avoids all host bare edges and all triangles, since the erased edge belonged to no surviving triangle. Returning the deleted pair contradicts the cap. Similarly each intrinsic mark is minority somewhere in every signing, or its deletion from its side would still hit every triangle. Thus every edge of $D$ marked only outside $D$ needs a witness in **each signable wing**. In particular for a link edge at $u$ with no $D$-tip, signability of $U_j$ requires a tip in $P_k$ since $x$ misses its $R$ end and $l$ cannot witness it. Interchange $u,x$ and $j,k$ for the other arm. More generally a mark on $D$ with no minority triangle there in a given remainder signing needs a minority witness in that wing.

Signability of $E$ is equivalent to that of $D$ because the site creates no triangles. Either signable nine implies it by restriction to the surviving marks. A signing of $D$ gives two extremizers on $E$ by adding the bare site on each intrinsic side. The order argument alone gives no rank-$s$ criticality. We use no such claim. If $E$ is unsignable then both nines are unsignable. The unconditional ceilings in [111, Domains](../111-synthesis/Domains.md) exclude an unsignable $E$ at $s=12$ ($59<60$). The stronger row with at most one low marked degree cannot simply be used on cut domains. Section 5 applies also when all three are unsignable.

## 3. Alternating minority witnesses

For $(r,c)=(u,y)$ or $(x,l)$ put $O=R\cap N(r)$, $Z=O\cap N(c)$, $B_T=T\cap N(c)\subseteq Q$. These $Z$ are the compulsory parts of $A,B$ in Bare §2. With shared tips keep the Bare enlargements for its selection test, including all old contacts outside $H$ supported against $J$ in $D$. Here only the actual crossing tips are forced. The link $L$ on $D\cap N(r)$ runs between $O$ and $T$, with $p$ isolated if present. This follows from the ten's return and tip independence. The forced set $Z\cup B_T$ is independent by clique freedom. Include $p$ as forced at $u$ only.

Consider any triangle-free spanning subgraph $F$ of $G[D]$ retaining all ambient bare edges and hitting each triangle of $D$. Its independent sets are ambient-safe. If a row $W$ independent in $F$ contains the forced set and covers all link edges absent from $F$, put two nonadjacent sites on $H,W$ over $F$. All spokes are bare. Independent selections return three paid roots, a fourth for the $H$ site and $r$ for the $W$ site. Indeed the latter excludes its bare contact and crossing tips, and no selected pair forms a link edge. No other crossing involving $r$ has a surviving tip, as in [Guard §2](../../JointRepair/Guard.md). This gives order $M(s)+1$ at cap $s$, impossible.

Fix any signing of $D$ and designate one sign positive. Freeze the positive side off $L$, including intrinsic bare edges there. We may change the inclusion of link edges independently subject to the following rules. No link edge is ambient bare, and a triangle of $D$ contains at most one link edge by clique freedom at $r$.

* Include an edge if some triangle on it has both other edges negative.
* Exclude it if some triangle on it has both others positive.
* Otherwise either choice works, even for an intrinsically bare link edge.

The rules are consistent by the original signing and ensure exactly the required triangle tests. Direct compulsory inclusions from $O$ to $T$ and compulsory exclusions from $T$ to $O$. There must be a directed path from $Z$ to $B_T$. Otherwise let $S$ be reachable from $Z$ and take
$$
 W=(O\cap S)\cup(T\setminus S)
$$
plus $p$ at $u$. No compulsory inclusion lies inside $W$ and no compulsory exclusion misses it. Exclude free edges internal to $W$ and include all other free ones. This gives the impossible row above.

A shortest path is simple of length 3, 5 or 7 by forced independence and $|T|=4$. Each odd edge is positive minority and each even edge negative minority in a triangle in $D$. Two consecutive witnessing tips cannot coincide because the shared spoke would need both signs. Interchanging signs gives the reverse directed demand for the same signing. This applies to both arms simultaneously. In particular it applies to the restriction of **either** nine's signing, regardless of the other nine. No coupling by similarity of unrelated Ramsey extremizers is involved.

## 4. A path using extremal selections of the same side

Take $F$ to be the restriction to $D$ of either side of a signable $U_i$. It satisfies the opening conditions of §3, even if it omits edges bare in $D$. In particular $F+h$ with row $H$ is a triangle-free extremizer of rank $s$. A live pair is one appearing together in an independent set of $F$ of size $s$, or one of size $s-1$ avoiding $H$. Equivalently the pair occurs in a top of $F+h$.

Direct **all** link edges in $F$ from $O$ to $T$, and only live link pairs from $T$ to $O$ (these are absent from $F$). Again $Z$ must reach $B_T$. Otherwise the same reachable cut yields an independent $W$ covering every live link pair. Add its site to $F+h$. A violation must use the new site and a top of $F+h$, since this graph has independence at most $s$. But that top avoids $W$ and contains no link edge, allowing exactly the restoration in §3. This contradiction proves the claim.

There is an extra endpoint test when $r$ is in the chosen remainder. For its full side graph $K$, take $W=N_K(r)\cap D$. This row is independent and covers every missing link edge by triangle splitting at $r$. It includes $p$ if required. Adding a site on it to $F+h$ must give a top of $F+h$ avoiding $W$. That top must contain a crossing tip of $rc$, or restoration works. Thus **each sign** occurs on the spokes from $r$ to crossing tips in $D$, with a missed tip certified by a top for each side. If $rc$ is also absent on that side, the missed tip must see $c$ on the side.

For a further check on these very labels, every nonedge of $F$ without a common neighbour in $F$ must be covered by one of the six wing neighbourhoods in $K$ by diameter two. If such a pair occurs in no top of $F+h$, a rank-$q$ top of $K$ through it must use at least two wing vertices. Indeed using at most one would leave at least $s$ points on $D$, already a top there. Neither the six neighbourhoods nor this top conclusion transfers to an arbitrary signing of $E$.

## 5. Joint erasure without a signing

Let $P$ be the union of the two link edge sets in $D$. For any batch $B'\subseteq P$ put $D'=G[D]-B'$ (edge deletion). Require each destroyed triangle of $D$ to contain a remaining edge bare in $D'$. Then intrinsic safety in $D'$ implies ambient safety on $D$, since all erased edges were ambient marks. This test is also necessary for that implication, by taking the three vertices of an unblocked destroyed triangle.

**Joint path test.** For each arm direct retained link edges forward from $O$ to $T$. Direct erased link edges and retained edges supported in $D'$ backward from $T$ to $O$. Both arms must still admit a directed path from $Z$ to $B_T$ of length 3, 5 or 7.

Indeed if reachability fails, the cut row of §3 is independent in $D'$ and covers all erased link edges as well as all supported retained ones. Install the two sites on $H,W$ over $D'$. Both rows are independent, so all new edges are bare and the old markings are unchanged from $D'$. A selection with the second site misses $W$, so no erased link pair can be taken together. The same holds for a supported retained pair. The other retained pairs are bare. Restoration now works as in §3. This proves the test, including when $D'$ is unsignable. At empty batch it gives the original Guard path condition. Erased pairs require the backward direction even though they are no longer edges.

One useful batch is obtained by starting with $P$ and restoring to the graph all erased edges of any destroyed triangle lacking a surviving bare blocker **outside** $P$, repeating until stable. This terminates since each unsuccessful round shrinks the batch. In fact every batch admitting such outside blockers remains a subset throughout, since a blocker bare after fewer deletions stays bare after more and cannot itself be deleted. At stability every retained link edge is supported in $D'$ by the triangle that caused its restoration, all of whose edges now remain. Consequently the odd steps must have surviving witnesses. The even steps can still use erased edges.

If this final $D'$ is signable, §3 applies on its surviving links with one change. Direct all erased edges backward unconditionally. The outside blockers remain in the frozen side, so every independent set is ambient-safe even after free choices on surviving link edges. The cut covers erased pairs, as required. Thus odd steps need minority witnesses in $D'$ and even steps need either erasure or opposite minority witnesses. Only a signing on the remaining triangles is needed.

## 6. Control and boundary

Run from the repository root with Python 3.10 or later, assertions enabled.

~~~text
python -B RamseyRelative/Parallel/120-domains/control.py
Guard family 21 linked True order 101 input 51 profiles 52 52 52 repaired 51 marks 619 to 311 traces 45
j lost marks 0 inside D 0
k lost marks 1 inside D 0
links 7 7 erased 14 destroyed triangles 14 bare blockers [(16, 18), (16, 64), (16, 65), (16, 70)]
u shortest path 3 -> absent
x shortest path 3 -> absent
~~~

[control.py](control.py) runs [guard.py](../../JointRepair/guard.py) on the linked case of [GuardFamily §4](../../JointRepair/GuardFamily.md), then enumerates triangles and bare pairs directly on its original labels. The loss count compares each whole remainder to ambient marks. All fourteen link edges can be erased together, with the listed bare blockers covering every destroyed triangle. No forward edge remains, so the path test fails even with all reverse arcs present. Equivalently the entire contact set at either root is now an independent row covering all erased conflicts. This is a local control, with no first-failure order assumption. The failure of a single independent auxiliary guard was already known.

**First remaining obstruction.** There may be surviving link edges on both arms after joint erasure, with enough distinct witnesses to carry both minority directions in every signing. We have no proof that the two six-vertex wings violate the live-pair or diameter tests then. In the all-unsignable case even the minority directions are unavailable unless an edited graph becomes signable. No general exclusion, fixed-order search, or new compiled Lean result is claimed.

The deductions above are paper proofs. The computation only checks the stated example. The source ref was unchanged at the pre-publication check. The checkout is based on 6c673c32fa0c636a110600bbd9a2e112e86d5bea. The links to 103 and 108 use the recorded revisions in [Sources.json](../111-synthesis/Sources.json). No endpoint or finite-order inputs were changed.
