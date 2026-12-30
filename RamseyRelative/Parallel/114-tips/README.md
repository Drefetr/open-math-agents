# 114 · Returning both families on one selection

**Paper result.** In the exceptional five-tip configuration with $J=\varnothing$, a minimum-marked failure forces simultaneous transversal inequalities on the **same** exterior maximum for every legal guard. With $k$ private tips of either or both types, fewer than $k$ deletions cannot clear their combined conflicts. The hub may be counted as one more label. In particular two tips can pay for a shared obstruction by discarding one old point and returning five. This works even if neither of their usual four-label covers nor the hub cover is possible. Section 5 separates the tests locally. [Sections 6–8](#6-both-paths-survive-every-independent-row-guard-on-the-unedited-exterior) give a family defeating every guard on the unedited exterior with both paths present, and a repair by link erasure. [Sections 9–11](#9-both-paths-and-all-guards-after-arbitrary-sequences-of-link-erasures) give examples surviving arbitrary sequences of erasures and a separate global repair. [Sections 12–13](#12-no-isolated-matching-can-pay-for-any-deletion) rule out every isolated-matching repair in a new family, even after erasures. [Sections 14–17](#14-a-globally-rigid-example-without-a-matching-repair) give a family with all these obstructions and no nonempty global partial signing. [Sections 18–21](#18-what-changes-at-a-first-failure) exclude that entire family at first-failure order and give six necessary walks or paths with maximum-set witnesses.

## 1. Inputs and forced tips

Use a finite simple $K_4$-free graph $G$, with safe sets avoiding triangles and edges having no triangle witness. We assume $S(G)\le C$. For the necessity statements take a least failing cap at $n=M(C)+1$, minimizing the number of marked edges at that order and cap. Here $M(C)=R(3,C+1)-1$ for positive $C$, $M(0)=0$. Smaller-cap comparison supplies order bounds only.

Use the order-twenty union case of [MixedRows §§2–3](../../JointRepair/MixedRows.md), with roots $x,u,y,v,w,l$ around $a$, minimum ambient rows $X_i,X_j,X_k$ of sizes $10,9,9$ for $ux,yv,wl$, and [Bare §§1–2](../../JointRepair/Bare.md). In particular the five tips at $ux$ are $a$ and four points of $D=V\setminus(X_j\cup X_k)$, and $X_i$ also contains $x,u,y,l,p$, with $up$ bare and $p\in T_{vw}$. Write $T_{ij}=N(i)\cap N(j)$,
$$
 H=D\cap T_{vw},\quad T=D\cap T_{ux},\quad J=H\cap T,\quad
 Q=T\setminus J,\quad R=D\setminus(T\cup\{p\}).
$$
Thus $|D|=n-15$, $|R|=n-20$. Initially $J=\varnothing$, $A=R\cap T_{uy}$, $B=R\cap T_{xl}$ and $W=D\setminus(A\cup B\cup H\cup Q)$. The ordinary ambient row property used below says that outside its row each endpoint has only marked spokes and an independent neighbourhood, and the pair has no common neighbour. Every opposite chord has just tip $a$ if present. These are structural inputs to the repair, independent of how they were obtained.

Take $L$ to be the private tips of $wl$ seeing $v$, and $Y$ the private tips of $yv$ seeing $w$. At $vw$ the exclusive covers at $v,w$ are just $w,v$. Off the opposite endpoint each link is bipartite, with first shore $T_{yv}$ or $T_{wl}$ respectively and second shore the rest (by the unit cover and clique exclusion). All spokes are marked since the only possible exclusive bare neighbour is the opposite endpoint, itself marked via $a$. If a shore combination were missing among common neighbours, flip the two bipartitions to make it $(+,+)$. Sign the two stars accordingly and $vw$ positive. Every touched triangle splits. Erasing positives makes retained negatives bare, so all safe sets lift and marks strictly decrease. This is [Reopening §2](../../JointRepair/Reopening.md) and [111 Returns §4](../111-synthesis/Returns.md). Thus both mixed combinations occur. Only $a$ is a shared own-pair tip, and the exact intersections with $X_i$ leave no other nonprivate own-pair tips here. Hence both families are nonempty, each of size at most four. Other private labels need not belong to them.

All of $P=L\cup Y\cup\{a\}$ and $H$ lie in the independent set $T_{vw}$. A $t\in L$ misses $y$ (else a shared own-pair tip), and $s\in Y$ misses $l$ likewise. In particular $s$ need not see any witness for a contact with $B$, whereas every $t$–$B$ edge is marked via $l$.

## 2. Which conflicts to count

All bare spokes below are tested in $G$. A supported edge is an edge with a common neighbour **in $D$**, even when we restrict its ends to a smaller set. For $f\in P$ let $I_f$ consist of singleton bare neighbours in $D$ and supported pairs in $G[D\cap N(f)]$. On any intrinsically safe $E\subseteq D$, avoiding these records is exactly safety of adjoining $f$ alone. Write restriction to $E$ for retaining records wholly inside $E$.

* For $x,y,v,t$ use $I_t$ off $A,Q$. Indeed $t$ is outside $X_j,X_i$, so neither $y,v$ nor $x$ has a link conflict with $t$ there. At $x$ reopening $p$ does nothing. The edge $yv$ has no tip in $D$, and the possible chord $xv$ has only tip $a$ and is marked. There is no triangle on the quartet. Thus even when $xt$ exists it is marked with no selected common contact.
* For $y,w,l,s$ use $I_s$ **plus** singleton $N(y)\cap N(s)\cap D$. The paid roots have independent marked contacts, $wl$ has no tip in $D$, $yw$ is absent and a chord $yl$ has only tip $a$. The label $s$ is outside $X_k$, so $ws$ is marked with no common contact there. The edge $ys$ is marked via $v$, but its common contacts must be excluded. No triangle is internal. This check does not move the bare spoke.

In either case, off $A,Q,H$, keep all forced singletons in $B$ and $W$. In particular **every bare $s$–$B$ contact** and every common $y,s$ contact in $B$ counts. As $B$ is independent, a supported pair going from $B$ to $W$ forces its $W$ end for a uniform guard confined to $W$. The supported pairs internal to $W$ require a vertex cover. This describes the single-tip cover tests. In the joint test keep actual pairs until after restriction to the selection, so deleting a $B$ point can clear many at once.

For the joint return take the independent roots $x,y,w$. Define records $F_f$ by adding to $I_f$ the singletons
$$
 D\cap N(f)\cap (N(x)\cup N(y)\cup N(w)).
$$
Off $A,Q$, the additional contacts for $s$ reduce to those at $y$, and for $t$ to those at $w$, by the same outside-row arguments. For $a$ use all three. Every spoke from $P$ to these roots, when present, is marked (cycle, own pair, $vw$ or the $x$ row). The roots have independent marked exterior contacts off $Q$. Since $P$ is independent, these records exhaust conflicts for **any** simultaneous return with those roots.

## 3. Joint inequality and repair

Start with the fifteen sites of [Guard §1](../../JointRepair/Guard.md) with group masks $192,52,3840,28672$ on $A,B,H,Q$. Allow any independent rows $U_i$ extending them, disjoint on adjacent sites. Put
$$
 K=U_6\cup(U_0\cap U_3)\cup(U_{12}\cap U_{14}).
$$
For $E\subseteq D$ and $Z\subseteq P$, let $d_E(Z)$ be the minimum number of points hitting every record in $\bigcup_{f\in Z}F_f$ restricted to $E$. In particular a pair requires just one deletion.

**Theorem.** For each such installation in a minimum-marked failure there is one intrinsically safe $E\subseteq D\setminus K$ of size $C-3$ containing $p$, meeting $B$ and $H\setminus\{p\}$, with
$$
 d_E(Z)\ge |Z|\qquad( Z\subseteq P ).
$$
For subsets of $L$ alone the same bound holds even using only $I_t$ for each $t$. Conversely if some nonempty $Z$ has $d_{D\setminus K}(Z)<|Z|$, the installation is a same-order repair. It suffices even to find such a $Z$ separately on each candidate $E$.

**Proof.** Keep $G[D]$. All new edges are bare by site triangle freedom, independent rows and disjointness across edges. Old marks are exactly those supported in $D$, so the output is clique-free in the required sense and strictly loses marks including $yv$. A violating selection projects to an intrinsic $E$ and independent sites. The profile in Bare §2 applies since extra contacts only remove choices. For clarity, with $H$ missed the paid four return and, if $Q$ is missed, each missed $A,B$ adds $u,x$ respectively. With $H$ hit three paid roots return, sufficient if $Q$ is hit. Otherwise $x$ returns as fourth if $B$ is missed, or $u$ if $A$ is missed and $p$ absent. The profile allows at most three if both arms are hit. Thus violation requires $C-3$ old points and four sites, $B,H$ hit, $A,Q$ missed and $p$ present. If only $p$ hits $H$, discard it and return both paid pairs and $u$, impossible. The four possible site sets are listed in §5, each forcing $K$ missed.

Now delete a transversal of size $d_E(Z)$ and add $x,y,w$ and all of $Z$. Section 2 proves ambient safety, hence
$$
 C-3-d_E(Z)+3+|Z|\le C.
$$
For $L$ alone use $x,y,v$ instead, valid simultaneously by independence. This proves the restrictions on any violation. Minimum marks forces a violation. Conversely the stated sufficient conditions rule out every violation, since a transversal restricts to any smaller domain. No minimum marks or numerical gap is needed for that direction. $\square$

## 4. Guard choices, multiplicities and shared tips

Use disjoint independent subsets of $W$ at 6, at both 0 and 3, and at both 12 and 14. The first must miss $N(A)$ and the last $N(Q)$. These suffice by the site masks (0 and 3 are nonadjacent, as are 12 and 14). In particular one can put **all** common $y,s$ contacts in $W$ for all $s$ at 6, since the $y$ row makes them independent and anticomplete to $A$. Put all common $w,t$ contacts in $W$ for all $t$ at 0 and 3, omitting overlaps. These are independent by the $w$ row and none can lie in $B$ since $wl$ has no tip in $D$. The last pair of sites can still take any independent remainder missing $N(Q)$. The same choices can include the hub's common contacts at $y,w$ in the corresponding colours. One can instead reserve colours for bare contacts or supported pairs as in §5.

For one tip of each type, after these first two colours, the residual records on $E$ are precisely the two intrinsic-link tests $I_t,I_s$ and any $y,s$ common contacts in selected $B$. Each family must have a record and their union cannot have a common point. Thus if one side consists of a single singleton, the other must exhibit a record disjoint from it. If each consists of one pair, those pairs must be disjoint. More generally two disjoint records or the three edges of a triangle certify transversal number at least two for a nonempty family of sets of size one or two with empty total intersection. Indeed if pairwise intersecting, start with two distinct intersecting pairs and take a record missing their intersection. On a safe $E$ the triangle alternative is impossible. Thus for every $s,t$ there must be two disjoint records in the union (they need not have different owners). This argument applies also to other legal guards with the full $F$ records.

For multiplicities, the theorem gives a simultaneous system of distinct representatives from the sets of points occurring in each label's records on $E$, by Hall's theorem, since all the points for a subfamily form a transversal. The transversal bound can be stronger. For example a star has many points and costs one deletion. Equivalently for **every** deletion of $m$ selected points, at most $m$ labels of $P$ become freely returnable with $x,y,w$. The first remaining obstruction is an exterior maximum of the stated kind for each guard on which these inequalities all hold, including the cheaper $L$ test. The selection may depend on the guard. Existence of such traces does not prove minimality.

**When $J$ is present.** Use the enlarged $A,B$ of Bare §2 and $W=D\setminus(A\cup B\cup H\cup Q)$. The same profile and trace apply by Bare. For the joint inequality include once, for each nonempty $Z$, the supported pairs of $D\cap N(x)$ in the transversal problem. Off $Q$ any such pair meets $J$, since $xp$ is absent and $R\cap N(x)$ independent. No new tip-root conflict occurs on $J$ since $P$ misses $H$. This proves the modified inequality by exactly the same deletion, including for $L$ alone. Alternatively omit $x$ and obtain $d_E(Z)\ge |Z|-1$ with no extra records. For $Y$ alone retain the full bound with no extra records using $y,w,l$ as in §2, since none of those three needs the $x$ check. Use actual legal rows here, as enlarged $A$ need not consist of $y$ neighbours.

## 5. A strict local separation and reproducibility

[tips.py](tips.py) specifies a 28-vertex example with one tip of each type. Start with the hub and cycle. Labels 7–10 see $y,v$ and 11–14 see $w,l$. Additionally $s=7$ sees $w$, $t=11$ sees $v$. Add $p$ on $u,v,w$, four $Q$ points on $x,u$, a singleton $A$ on $u,y$, two points $b,b_2$ of $B$ on $x,l$, and $h$ on $v,w$. Each of $z,r,c,d$ sees $A$ and the first $Q$ point. Add the following edges and no others.
$$
 sb,\ tb,\ tb_2,\ tz,\ tr,\ Ab,\ Ab_2,\ br,\ b_2z,\ zr,\ cd,\ ca,\ cx,\ da,\ dw.
$$

With the prescribed masks no $B$ point can be in $K$ (the required placements conflict with a neighbouring $B$ site). Each of $c,d,z,r$ can enter $K$ only via 0 and 3 because of $A,Q$. Thus the hub quartet cannot guard both $c,d$ since they are adjacent and force triangles through $ax,aw$. The $t$ quartet cannot guard both $z,r$ since they are adjacent and the two supported pairs $b_2z,br$ have witness $A$. The $s$ quartet cannot guard the bare $sb$. These are failures of the uniform independent-row coverage tests, for **every** extension of the prescribed rows because illegality of an individual placement persists under additions. They are not claims about all possible restorations.

Put $z$ at 0 and 3. Discard $b$ if selected. Now $s$ has no remaining exterior contacts and $t$ can see only $b_2,r$ off the guard and discarded point. They are nonadjacent and both spokes are marked. Neither creates a common contact with an adjacent returning root. Hence $x,y,w,s,t$ return, gaining at least four. The example has cap slack even before these extra contacts. It separates cover criteria only.

From this directory at the pinned source run `python -B tips.py` (Python 3.13.4, standard library) to reproduce the following output.

~~~text
Forced selections [[0, 3, 6, 12], [0, 6, 7, 14], [0, 6, 12, 14], [1, 3, 6, 12]]
Guard family 21 linked True order 101 input 51 profiles 52 52 52 repaired 51 marks 619 to 311 traces 45
Local joint lifts 128 caps 21 14 14 marks 70 to 14
~~~

The first two lines use [guard.py](../../JointRepair/guard.py) unchanged, including [GuardFamily §4](../../JointRepair/GuardFamily.md)'s shared-witness control. The last line gives input, base and extended caps. The script checks common-neighbour independence on each edge, the stated minimum rows by enumerating smaller exclusive covers after mandatory bare contacts, all three placements per critical point, the individual conflicts, and every subset of the eligible domain for the joint lift. Marks are recomputed on each graph. The imported cap solver groups independent twins and branches on a forbidden pair or triangle, deleting one whole class at its weight and minimizing recursively. A surviving twin can always be duplicated, so this covers an optimum. The script is a local test, not a finite-order Ramsey exclusion.

**Scope.** These are paper proofs with deterministic Python checks. No new Lean compilation or conjectural computational exclusion is claimed. The starting commit on `research/rr-joint-repair` was `6c673c32fa0c636a110600bbd9a2e112e86d5bea`. The assignment branch was absent at initial refresh. No later source changes are incorporated.

## 6. Both paths survive every independent-row guard on the unedited exterior

**Answer to the follow-up (paper theorem).** Yes under the local hypotheses. For each $m\ge21$ and independently $1\le |Y|,|L|\le4$ there is a host of order $2m+63$ and exact cap $C=m+34$, with $J=\varnothing$, both alternating paths with the same witness, and the following property. For **every** legal extension in §3, even allowing the Bare enlargements of $A,B$, the output has safe size exactly $C+1$. One fixed list of four sites works throughout. The exterior maximum can depend on the rows. On it there are disjoint records for every label in $P$ simultaneously. The conclusion includes one tip of each type. This is a structural separation of the tests. Section 8 actually repairs these hosts after a change in $D$, so they cannot be minimum-marked failures.

### Specification

Use [GuardFamily §§1,4](../../JointRepair/GuardFamily.md) at parameter $m$ in its shared-witness version, with the following changes. In this section call its sets of four private labels $Y^*,L^*$ and reserve $Y,L$ for the active subsets. Write $q_0,q_1,q_2,q_3$ for the four points of $Q$ in construction order. Write $c,d,e$ for the three singletons of the hub block.

* Keep $w$ adjacent to just the first $|Y|$ labels of $Y^*$ and $v$ to just the first $|L|$ of $L^*$. Keep all own-pair contacts.
* Replace $cy$ by $cx$. Move the added contacts $x,q_0,q_1,z$ of $e$ to $c$ (including $cx$ just once). Thus $s_x=c$. Join $c,e$ to $A_2$, and $d$ to $A_1$. Add $dq_2,eq_3$.
* In each of the other two blocks join its first part to $A_1,q_1$, second to $A_2,q_2$, third to $A_2,q_3$, retaining old joins. Subscripts on $A,B$ here denote the parts of GuardFamily.
* Increase $B_0$ by four independent twins, so $|B|=m+4$. No other changes.

[The checker](survive.py) constructs this literally from the pinned builder. It certifies clique exclusion, the exact rows and prices, root contacts, and all 16 choices of active sizes at $m=21$. This is sufficient for these local assertions at every $m$ because the only changes are further independent twins in the residual $A_0$ and in $B_0$. A clique uses each twin class at most once. The displayed covers still cover the duplicated links, and restricting a cheaper cover to the old vertices would contradict minimality there (marks on old edges are unchanged). In both classes all root spokes are already marked. No duplicated label is a tip of an own pair.

The two paths are
$$
 a_1,q_0,s_u,q_1\qquad b_1,q_0,c,q_1
 \quad (a_1\in A_1,\ b_1\in B_1).
$$
They lie respectively in the $u,x$ links on $D$. The ends see the corresponding partner $y,l$, the internal vertices miss it, and $z\in D$ witnesses **all six edges**. Thus [Guard §2](../../JointRepair/Guard.md) really has an obstruction on both arms. Moreover every $H,B$ pair has a common witness in $D$, even for $B$ enlarged by $c$, and the $p$ link on $D$ is edgeless. For $p$ use $z$ or $r$, for $H_0$ use the residual $A_0$ or (against $c$) $q_0$. Thus the specific thinning and completion of Bare §5 do not remove the obstruction.

### Paper upper bound

Here are details to account for changes in marks. Budget $m+4$ for the arms (count $s_u$ with $A$), 22 for the three complete tripartite blocks, four for $Q,H_0$, one for $p,z,r$, and three for the six roots and hub. This sums to $C$. The blocks respect their bounds since a selection misses one whole part in each. The join of $H_0$ to $Q$ stays bare. The edges $pz,pr$ are bare, giving at most two auxiliaries. At most six roots and hub together are possible, since the hub restricts the roots to an independent set on the cycle.

First account for the last three budgets.

* If neither $Q$ nor $H_0$ is hit, the four unused units pay for all excess.
* If $Q$ is hit, $r$ is excluded by bare edges. The edge $zq_3$ remains bare, so using $z$ costs a missing $Q$ point. With only $q_0$ hit the three missing points already pay for the entire root excess. Otherwise $uy,xl$ cannot be taken in full, giving at most four roots and hub together. Without $p$ the fourth is paid by the spare auxiliary unit or a missing $Q$ point. With $p$, $u$ is forbidden and $vw$ cannot be taken in full. Four then requires $a,x,y,w$, excluding both $c,d$ by triangles and losing one in the first block.
* If $H_0$ and $B$ are hit the forbidden pairs are $vw,xl$, giving the same bound of four and the same first-block charge with $p$. Without $p$ at most one extra unit remains to pay if both $z,r$ occur. With $H_0$ but no $B$ allow all four excess units below.

It remains to pay for private labels and any outstanding excess. The residual $A_0$ has a bare join to $B$, and $B_0$ to $A_1,A_2,s_u$. These joins have no common witness by the construction. So when both arms are hit at most 21 arm points occur and $Y^*$ is excluded by its bare join to the selected part of $B_1\cup B_2$. The saving of at least four pays for $L^*$. With $H_0$ hit as well, only $s_u,A_1$ remain possible on the first arm, increasing the saving to at least nine.

With just the first arm hit there are at most $m$ points, saving four for $L^*$. Any $Y^*$ costs at least five more, since either one of $A_1,A_2$ is missing or both first parts of the $Y^*$ block are excluded by triangles. With $H_0$ present there are at most six arm points, enough slack even for eight private labels and four excess units. The empty-arm case is immediate by the same count.

With just $B$ hit but $B_0$ absent at most ten arm points occur. Otherwise $B_0$ excludes $r$ by bare edges. Any $Y^*$ excludes all ten of $B_1,B_2$. If $Y^*$ is absent, a point of $L^*$ **or** $z$ costs five by $B_1,B_2$ and the first two parts of the $L^*$ block. This pays for all of $L^*$ and even a separate charge for $z$. These charges avoid the hub block. This proves $S(G)\le C$ without a solver.

## 7. One list defeats every extension

Fix $I=\{0,6,12,14\}$. It is independent. Each of its sites has a neighbour in the $B$ group and one in the $H$ group, so no row there can contain a $B$ or $H$ point. Every block point sees both $A$ and $Q$, hence cannot occur at 6, 12 or 14. Site 0 has an independent row, meeting at most one part in each block. Omit that part (any one if untouched) and let $K'$ be the other two parts from each block. Use
$$
 E=H\cup B\cup K',
$$
where $B$ here is the actual $xl$ class, even if the prescribed group was enlarged. The argument works for enlargements since these only impose additional row constraints.

This set avoids even the union of the four rows. It has size $5+(m+4)+22=C-3$. It is intrinsically safe in $D$ since within-block edges have an omitted witness, and the only further edges are from the $L^*$ block to $B_1,B_2$, witnessed by $z$. No selected triangle occurs. Returning $y,l,v$ proves equality in the input cap and maximality in $D$. The four sites give $C+1$. The Bare profile in §3 bounds the output by $C+1$ since the only underpaid lists have four sites and always return three roots.

More explicitly, take one tip of each type. The hub has a singleton in $E\cap\{c,d\}$ via $x$ or $w$. A selected first or second part of the $L^*$ block supplies a supported pair with its corresponding $B_i$ for $t$. Choose a bare $s$ contact from the **other** $B_i$. These records are disjoint. For multiplicities the selected part and its corresponding $B_i$ contain a complete bipartite graph with five vertices per side. Use distinct edges of a matching for all $L$, and distinct points on the other $B_i$ for all $Y$. They work simultaneously with the hub, even using only $I_t$ for $L$. Thus the full transversal inequalities hold by a packing, with no dependence on a separate selection for each subfamily.

## 8. A repair by erasing at a hub contact

There is a stronger necessary condition at minimum marks. Keep $J=\varnothing$. In $G[D]$ choose **any** centre $f$. In any collection of nontrivial bipartite components of its link choose one shore per component and erase the spokes to those shores. Repeat if desired on the current graph. Call the result $D'$ on the same vertex set.

**Transfer.** The trace and all inequalities of §3 must still hold for every installation legal on $D'$, with $E$ intrinsically safe in $D'$. Use the original classes and the original records. Indeed each erasure lifts safe sets to the preceding graph by the argument of [Bare §5](../../JointRepair/Bare.md). Every erased edge was marked, and in every destroyed triangle the spoke to the retained shore is now bare because all its link neighbours were on the erased shore. No old bare edge was erased. Thus the final selection lifts all the way to $G[D]$. All site tests of independence are on $D'$, and output marks are exactly marks of $D'$, still strictly fewer than in $G$. The original record tests remain sufficient. In particular do **not** simply drop conflicts from erased edges of $G[D]$, since their ends might now both be selected. More sharply a pair record may be discarded if the edge survives but is bare at any stage through which the selection lifts.

**One-centre corollary.** Suppose the hub contacts $Z=N(a)\cap D$ have a point $f$ with $Z\setminus\{f\}$ independent. Then a minimum-marked failure requires, in the link of $f$ on $D$, an isolated $A$ neighbour, a nonbipartite component meeting $A$, or two $A$ neighbours on opposite shores of a bipartite component. Otherwise erase the shores meeting $A$, put $f$ at 6 and all other hub contacts at both 0 and 3. These rows are legal since $Z$ misses the four prescribed classes by tip independence, and now $f$ misses $A$. The exceptional lists miss all hub contacts and return $a,x,y,w$. The same conclusion holds with $Q$ replacing $A$, using 12 and 14 instead of 6. More generally the obstruction must persist after every prior sequence of the indicated erasures, using the current link and current independence but the original $Z$.

In §6 take $f=c$. Its link in $D$ is connected and bipartite with shores
$$
 A_2\cup\{q_0,q_1,d\},\qquad \{e,z\}.
$$
Indeed $e$ sees $d,A_2$ there, and $z$ sees $A_2,q_0,q_1$. Erase the first shore. The remaining spokes to $e,z$ are bare. Now $Z=\{c,d\}$ is covered by $c$ at 6 and $d$ at both 0 and 3. This gives a same-order strict mark decrease at cap $C$ for the entire family, despite the failure of **every** independent-row extension before erasure.

The question beyond this family is whether both alternating paths can coexist at minimum marks with the simultaneous inequalities for all guards **after** such exterior changes. The examples settle the question on the unedited domain only. Paths and witnesses in §§6–7 are all in the original $D$. They are not asserted to survive the repair.

### Reproduction

Run `python -B survive.py` from this directory. This uses the same pinned Python controls as §5. Output with Python 3.13.4 follows.

~~~text
parameter 21 order 105 cap 55 base 56 marks 791 to 442 traces 27
after erasure and hub guard 55 marks 426
multiplicity pairs 16 traces 432
parameter 25 order 113 cap 59 base 60 marks 807 to 442 traces 27
after erasure and hub guard 59 marks 426
multiplicity pairs 16 traces 432
~~~

For each parameter the exact solver checks the input, base and edited caps for the one-tip case. For each multiplicity pair the script checks every one of the $3^3$ omitted-part choices, the disjoint record supplies, the masks excluding further placements on the fixed list, the link erasure and final mark recount. The all-guard quantifier is proved by the reduction to these omissions in §7. No Ramsey endpoint or new compiled Lean result is used.

## 9. Both paths and all guards after arbitrary sequences of link erasures

**Answer under the local hypotheses.** Yes, including $J=\varnothing$ and $|Y|=|L|=1$. For each pair of sizes in §§6–7 and any integer $h\ge0$, there is a host admitting sequences of $h$ nonempty link erasures on its exterior. After **every** sequence, including a maximal one, the following hold.

* Both paths survive with the same middle-edge witness and indeed all six original supports.
* Every legal independent-row extension of the prescribed masks, including the Bare enlargements, gives safe size exactly one above the input cap. The list $\{0,6,12,14\}$ still suffices.
* One exterior maximum avoiding all four rows satisfies every simultaneous inequality by disjoint records, including the cheaper $L$ test and the hub. It may be chosen after seeing the rows.

The construction below is explicit. Section 10 gives a separate strengthening for general edge deletions, using one classical existence theorem. Neither construction is a minimum-marked failure. Section 11 gives a strict repair that works for both.

### Attachments and their cost

Use the host of §6 and call its exterior $D_0$, its cap $C_0=m+34$. Partition $D_0$ by identical open neighbourhoods in the whole host. Each class is independent, and two classes are completely joined or anticomplete. For each pair of joined classes whose edges are marked **in $D_0$**, attach one copy of the following graph along that pair. Replace the ends of its distinguished edge by the two classes, retaining their old join. All other vertices are fresh, with no other contacts at this step. The same construction works using singleton classes.

Take the icosahedron graph. Use a north pole adjacent to the upper pentagon, a south pole adjacent to the lower pentagon, and edges from lower point $i$ to upper points $i,i+1$ modulo five. Distinguish the edge from the north pole to upper point zero. Every neighbourhood is a five-cycle, by inspection of the two poles and the two rings, so there is no four-clique. In a copy with duplicated ends every edge still belongs to an ordinary copy, by choosing representatives including its endpoints.

Also add $h$ fresh vertices, each joined to just the ends of one of the two middle edges $q_0s_u,q_0c$ of §6. The assignment between those edges is arbitrary. Let $U$ consist of all fresh vertices so far, including these $h$ additional tips, and put $k=|U|$. For each $i\in U$ add one more vertex $b_i$ with neighbourhood exactly
$$
 \{i,x,l,r,a_0\},
$$
where $r$ is the auxiliary of GuardFamily and $a_0$ is a fixed point of the residual $A_0$. Denote the new $B$ points by $B^+=\{b_i:i\in U\}$. The new exterior is $D=D_0\cup U\cup B^+$.

**Verification.** Neither $r$ nor $a_0$ is incident with an edge marked in $D_0$. For $r$ its exterior neighbours are $p,B_0,Q$, independent by construction. For $a_0$ they are $B,H_0$, again independent. Neither is an end of the two middle edges. Hence neither sees $U$. In the displayed neighbourhood of $b_i$ the only edge is $xl$. In particular $ib_i$ is bare. A clique containing a fresh point of $U$ and avoiding $B^+$ is confined to its attachment (or its single added triangle). The enlarged host is $K_4$-free. The only old edges receiving new witnesses are already marked, including $xl$ via the hub. In the exterior every old bare edge stays bare.

The three rows stay minimum. The only new root spokes go from $x,l$ to $B^+$ and are marked via $xl$. The fixed covers at $x,l$ already contain $l,x$ respectively. No own-pair tips are added, and a cheaper cover would restrict to a cheaper old one. Thus the same prices, $J$, tip sets and bare spoke apply. The actual $A$ is unchanged and the actual second arm is $B\cup B^+$. For the common-neighbour check against $B^+$ use $r$ for $p$ and $a_0$ for every point of $H_0$. These edges are bare in the exterior, so this check persists under link erasures.

A safe set projects to a safe set in the old host because its old marks are unchanged. It uses at most one point of each $\{i,b_i\}$. Hence the cap is at most $C_0+k$ at order $2m+63+2k$. Equality will follow from the selections below. This cost calculation needs no estimate on the safe size of the attachments.

### Why no sequence reaches the old marked edges

Consider the first erasure deleting any edge of an attached icosahedron, counting the distinguished old edges too. At the centre of that erasure the other endpoint lies in a five-cycle of the current link, from a representative copy containing the edge. That entire cycle is still present by the first-deletion choice. Its component is nonbipartite, a contradiction. Every marked edge of $D_0$ is covered, and bare edges cannot be deleted by the rule.

In fact the only possible steps are at the additional $h$ tips. As long as both spokes of such a tip remain, its link contains just their opposite edge and the isolated $b_i$. At either old endpoint the tip belongs to the component of the other old endpoint, already nonbipartite. After removing either spoke the other becomes bare. Thus each of the $h$ tips can be left intact or lose either one spoke, independently. There are precisely $3^h$ reachable edge sets, and maximal sequences have length $h$. In particular this is not just an example with no legal first step.

Now choose the four rows as in §7 after any sequence and any legal installation. The blocks, all their inhibiting contacts with $A,Q$, and all supports inside $D_0$ are unchanged. Each of the four sites is adjacent to a prescribed $B$ site, so cannot see $B^+$. Omit the parts touched by site 0 as before. Enlarge the old selection $E$ by **all** of $B^+$. None of $r,a_0,U$ is selected, hence these extra points are isolated in the selection. It is intrinsically safe in the current exterior, has size $C_0+k-3$, and still accepts $y,l,v$ in the original enlarged host (the new $l$ spokes are marked via $x$). This proves the asserted input cap and exterior maximum. The same disjoint records work because their old spokes and pair witnesses persist. The four sites add one too many, and the profile upper bound still applies by safe-set lifting through the erasures. All output marks are marks of the current exterior, with at least $yv$ lost.

## 10. An obstruction for all deletions admitting identity lifts

Here the preservation condition on a spanning subgraph $D'$ requires that every intrinsically safe set **after** deletion must be intrinsically safe **before**, with exactly the same labels. This allows more than the link procedure.

**Characterization.** Such a deletion cannot erase a bare edge, by testing the pair. Every triangle it breaks must contain a surviving edge now bare, by testing the triple. These conditions suffice since they address all original forbidden pairs and triples. Equivalently sign the deleted edges positive and the surviving formerly marked edges now bare negative. Every touched triangle contains both signs (a negative edge has lost every witness). Conversely such a partial signing on marked edges permits deleting its positives. This is the local form of [111 Returns §4](../111-synthesis/Returns.md).

For a second construction replace the icosahedron by an edge-minimal $K_4$-free graph $F$ in which every two-colouring of the edges has a monochromatic triangle. Such graphs exist by the edge Folkman theorem, for example see [Dudek and Rödl, *On the Folkman Number f(2, 3, 4)*, Introduction](https://rucinski.home.amu.edu.pl/tra/zima11/DR.pdf). Minimize by deleting edges and discard isolated vertices. Every edge is in a triangle, since otherwise any good colouring without it would extend. Distinguish any edge.

No nonempty partial signing can touch $F$. Otherwise colour the proper subgraph of unsigned edges with no monochromatic triangle by minimality. Together with the signs this colours all edges, with every touched triangle already split, impossible. A signing in the larger graph restricts to a signing on each representative copy. Thus no deletion satisfying the characterization can remove a copy edge, even if many edges are removed together. This holds throughout a sequence by composition. Old bare edges are protected by the pair test. The only possible removals are again one spoke per additional tip at most, since deleting both would leave its original triangle with just the still marked old edge. Section 9 now applies, including the exact set of reachable states.

For these hosts one can even require only that sets safe after the edit lift unchanged to **ambient** safety on the input. Indeed every edge of $D_0$ marked in the host is already marked in $D_0$. The checker verifies this at $m=21$ with all private tips active, which suffices because switching off tips does not change $D_0$ or add witnesses, and increasing $m$ only duplicates existing classes. Every new exterior triangle witness needed for a new mark is inside $D$ as well. Thus ambient and intrinsic forbidden pairs on the input exterior coincide. This strengthening concerns identity lifts, and does not restrict arbitrary changes of labels during restoration.

## 11. Why these examples do not settle minimum marks

There is a direct same-order repair for both constructions. Detach the $k$ pairs $ib_i$ by keeping just their matching on the added vertices and deleting their contacts to the old graph. The old host and the matching now form a disjoint union with cap $C_0+k$. The old marks are unchanged and every $xb_i$ mark is lost. This is a strict decrease. It uses a global cap calculation and need not preserve individual safe selections on the old exterior.

More generally if deleting $2k$ vertices leaves intrinsic cap at most $C-k$ and any incident mark was lost, replacing them by an isolated matching gives the same contradiction. At a least failure the order bound by itself rules out that cheap remainder for $1\le k\le C$ since adjoining $k$ isolated edges to a triangle-free extremal graph gives $M(C)\ge M(C-k)+2k$, so the remainder has order greater than $M(C-k)$. This uses only smaller-cap induction.

The remaining issue is a genuinely minimum-marked failure. Even the stronger identity-lift deletion test on $D$ cannot alone enforce the missing unit from these local hypotheses. The examples exploit vertices that can be detached in pairs at exact cost. They give no evidence that the same obstruction survives the smaller-cap order bounds on every remainder.

### Reproduction of the explicit construction

Run `python -B protected.py` here after the earlier controls. Output with Python 3.13.4 follows.

~~~text
tips 1 1 copies 42 pairs 422 order 949 cap 477 guarded 478
states 9 traces 243 ambient marks 3561 after detaching 791
tips 4 4 copies 42 pairs 422 order 949 cap 477 guarded 478
states 9 traces 243 ambient marks 3567 after detaching 797
~~~

The checker uses $m=21$ and one additional tip on each middle edge. For each of the nine states it two-colours every nontrivial link component, checking both possible shores of every bipartite component against the claimed transitions. It checks all 27 omissions in each state and recounts marks before and after detachment. The cap lines use the exact transfer proof above and the §6 base cap. The all-guard assertion follows from §7. Section 10 is a paper argument only. No numerical Ramsey exclusion or Lean compilation is claimed.

## 12. No isolated matching can pay for any deletion

**Follow-up theorem (local hypotheses, paper proof).** Yes. There are hosts with $J=\varnothing$, exactly one tip of each type, and both supported paths, for which every guard of §3 after every sequence of §8 link erasures still costs $C+1$, with simultaneous disjoint records on a single exterior maximum. In addition, for the input and even for the host $G'$ obtained by making just those exterior erasures inside the input,
$$
 S(G')=C,\qquad S(G'-F)> C-|F|/2\quad
 (\varnothing\ne F\subseteq V).
$$
The safe number on the left uses **recomputed** marks. Thus for every $k\ge1$, no deletion of $2k$ points can be paid for by installing $k$ disjoint isolated edges. This covers arbitrary choices of deleted vertices, with no requirement that they start out paired. The matching operation here is that of §11.

There are arbitrarily long nonempty erasure sequences. The examples still admit a different strict mark decrease, described at the end. Nothing here asserts global minimum marks.

### Method

Use a large triangle-free graph with eleven families of maximum independent sets before weighting. One family supplies the old compulsory selections. Nine others supply different maximum safe sets with controlled losses under deletions. Within these nine choices a missing tip can sometimes be replaced by a root. The last index helps us specify which old labels are available. This avoids paying for protective attachments with disjoint pairs as in §9.

### The finite part

All labels and edges are as follows, with no unlisted joins. See [matching.py](matching.py) for an executable specification.

1. Take §6 at $m=21$, one active tip of each type (labels 7 and 11). Remove the four edges from $q_2,q_3$ to $y,l$. Call this 105-point graph the seed. Its cap is still 55. The lower selections of §7 are unchanged. For the upper bound the only change to the count in §6 is when $Q$ is hit without $q_1$. Then $ux$ is forbidden in full. With $p$ present, $u$ is forbidden and $vw$ is forbidden in full, allowing at most four roots and hub together, paid by the missing $q_1$. Without $p$ at most five are possible. Use the missing $q_1$ and either the unused auxiliary unit or the missing $q_3$ when $z$ is used. The $r,Q$ join and $zq_3$ are still bare. All arm charges are unchanged. The script independently checks the seed cap.
2. Protect its exterior $D_0$ by the 42 icosahedra on class pairs of §9. Add $h\ge0$ extra tips alternately on the two middle edges, starting at $q_0s_u$. **Omit** the vertices $b_i$ of §9. The extra tips in this step refer to edges inside $D_0$, unrelated to $Y,L$.
3. For each paid pair, in the order $(x,u),(y,v),(w,l)$, take a pool of three labels. They are respectively $(q_0,q_2,q_3)$, the three inactive private tips of $yv$, and the three inactive private tips of $wl$, in construction order. Each sees exactly its paid pair among the roots. Write $P_9$ for the union of the pools. The crossing mate $r^*$ of a root $r$ is its partner in $xl,uy,vw$.
4. For each ordinary index $j=1,\ldots,9$, assign to the first and second root of each paid pair the pool points at positions $j-1,j$ modulo three, starting positions at zero. Denote these six distinct labels by $t_{jr}$. Add a vertex $e_j$ seeing only $a$ at this step. For each root add $z_{jr}$ on $r,r^*,t_{jr}$ and $d_{jr}$ on $z_{jr},t_{jr}$. Thus $d_{jr}$ supports a selected edge when neither root is used. Whenever $r=x,u$, attach a fresh icosahedron along the triangular face $t_{jr},z_{jr},d_{jr}$, adding nine vertices. This uses 18 further icosahedra. For the other four roots the assigned tip lies outside the exterior. The $z_{jr}$ here are new labels, distinct from the old common witness $z$.

These steps give $804+h$ vertices. The new triangles through a root are on its crossing and on its assigned tip. The mate $r^*$ misses $t_{jr}$. The added $z_{jr}$ are independent, and any four-clique using an interior point of a face attachment would lie in that icosahedron. No old bare edge is promoted. The row covers remain valid because at each endpoint the crossing neighbour is covered and own tips are already deleted.

### The eleven stars

Set $W_*=1000+h$. Take all 330 four-subsets $S$ of $\{0,1,\ldots,10\}$ as types. Each type is an independent class of size initially $W_*$. Completely join two classes exactly when their types are disjoint. The star $K_i$ is the union of types containing $i$. Increase class sizes as follows.

* Add ten to each cyclic interval of length four on $1,\ldots,9$.
* Add one for each of five successive groups of four in the list $1,\ldots,10,1,\ldots,10$.

Thus there are 95 additional points. The star sizes are $120W_*$ at 0, $120W_*+42$ at ordinary indices, and $120W_*+2$ at 10. The added increments are cumulative. No three types are pairwise disjoint.

For each nonroot of the finite part specify its allowed indices. This includes the hub among nonroots.

| Vertex | Allowed indices |
|---|---|
| Seed nonroot outside $P_9$ | 0 |
| $t\in P_9$ | 0 and each ordinary $j$ assigning $t$ |
| $z_{jr},e_j$ | $j$ only |
| All remaining finite nonroots | none |

For each such vertex $b$ and each forbidden index $i$, choose the lexicographically first four-subset containing $10,i$ and avoiding all allowed indices of $b$. This exists since at most seven indices are allowed and 10 is always forbidden. Collapse repeated choices for that vertex. In each chosen type give $b$ one neighbour, using distinct vertices for distinct requests within a type. There are fewer requests per type than $W_*$. Every vertex of $K_0$, including the unused ones, is also joined to $x,l$ unless its assigned nonroot sees either of those two, in which case join it to $v,w$ instead. In that case the nonroot misses both $v,w$, since no seed vertex receives an assignment in $K_0$, and the only possible offending new nonroot is a $z_{jr}$ on $xl$. No other stars receive root contacts except through their intersection with $K_0$.

Finally add one vertex $f$ seeing $K_0$, the original $B,H$ of the seed and the singleton $c=s_x$. This neighbourhood is independent. In particular $f$ supplies a common witness for every selected $H,B$ pair in the special traces, also against $c$ if the second arm is enlarged. Its edges are bare.

All edges between types are bare. A common finite nonroot would require both types to contain 10, a common root would require both to contain 0, and $f$ only sees star vertices in $K_0$. Likewise each assigned edge to a nonroot is bare, since there is only one assignment per vertex of a type and its two possible root contacts were chosen to miss that nonroot. Thus the only new triangles in this step have an edge $xl$ or $vw$ and a point of $K_0$. This verifies clique exclusion and leaves all old marks unchanged. The new root contacts are marked via the crossing partner, so the original rows still suffice. Restriction proves minimality of their prices. The paid tips, $p$, the intersection data and the original alternating paths are unchanged. In particular the assignments add no bare spoke at a root.

### Exact cap

The resulting order and cap are
$$
 n=330W_*+95+805+h,\qquad C=120W_*+55.
$$

Here is a short proof of the needed intersecting-family bound including equality. In any cyclic order of eleven points, the starting positions of pairwise intersecting four-intervals have pairwise circular distance at most three. They fit into four successive positions because, relative to one start, the extreme offsets on the two sides have sum of absolute values at most six, so distance at most three forces that sum at most three. Thus at most four intervals occur. Averaging over cyclic orders gives at most $330\cdot4/11=120$ types.

At equality every order gives exactly the four intervals through a unique point. Swapping adjacent labels away from that point preserves its identity. Indeed only the two starts four positions apart at the swap boundaries can change membership, so at most one of the chosen four starts is lost. A change of centre by one position requires exchanging the two extreme starts of the union of the old and new runs. Those starts determine the swap uniquely, and the swap would involve the old centre. Larger shifts cannot retain three starts. Adjacent swaps on the other ten positions generate every order fixing that centre. Hence all four-sets through that label occur, proving equality only for a star.

Any safe set uses pairwise intersecting types. At most 119 types give size at most $119W_*+95+805+h<C$. Otherwise all 120 types of a star are touched. Thus $f$ is excluded by a point of a touched type containing 0. Individual assigned neighbours may be missing even in occupied types. For every selected forbidden nonroot charge one missing assigned neighbour in a type of this star. The charges are injective by construction. Discard those nonroots in the count, paying them from the missing star points. The remaining finite selection is safe in the original finite part, since no marks there changed.

At 0 the seed contributes at most 55. At 10 at most six roots remain. At $j=1,\ldots,9$ the available points split into six disjoint triangles
$$
 \{r,z_{jr},t_{jr}\}
$$
and the one point $e_j$, since $a$ is forbidden at this index. Thus at most 13 points remain. Equality is attained with all of $K_j$, its $e_j$, all six $z_{jr}$ and all six assigned tips. The only selected edges are $z_{jr}t_{jr}$, supported by their respective $d_{jr}$. This proves the cap. The special star also attains it, as shown next.

## 13. Erasures, guards and arbitrary vertex deletions

### Exterior edits

Every marked edge of $D_0$ still lies in a representative icosahedron. The only new triangles in the exterior outside the 42 attachments and the extra $h$ tips are the 18 face attachments, including their base faces. Indeed each $z_{jr}$ sees just its assigned tip and its witness among the finite exterior before attachments, or just its witness when that tip is outside. The star edges and the edges at $f$ within the exterior are bare. Thus the proof of §9 applies to all 60 copies. The only nontrivial link erasures are at the $h$ extra tips, independently removing at most one spoke per tip. Each such step also lifts safety in the whole host, since the only triangle through that tip is the one being broken and its other spoke becomes bare. The ordinary maximum selections use no such tip or support. Consequently $S(G')=C$ throughout.

For any legal installation in the resulting exterior, take the special star and the old selection from §7,
$$
 E=K_0\cup B\cup H\cup K'.
$$
Here $B,H$ refer just to the seed, and $K'$ takes two parts per block avoiding site 0. Every point of $K_0$ belongs to the actual $B$ or $H$ of the new graph. So the same four sites avoid all of $E$ by the old mask argument. No assigned contact of $K_0$ lies in the seed. Thus $E$ is intrinsically safe of size $C-3$, still accepting $y,l,v$. The only additional selected root spokes are marked via $x$ or $w$, neither selected. The records of §7 for $a,s,t$ persist unchanged on this selection, including the supported pair for $t$ and the bare singleton for $s$. Hence all the inequalities hold on this one maximum, and the output cap is exactly $C+1$ by the profile. All claims use the current graph for exterior supports. In particular $z$ still witnesses the six path edges. The original $H,B$ common-neighbour completion cannot forbid these traces because of $f$.

### Deletion proof

Fix any nonempty deletion set $F$ in $G'$. We give a finite averaging argument over nine ordinary stars and two alternating triples of roots. All witnesses used below must survive in $G'-F$.

Choose $j$ uniformly from $1,\ldots,9$ and independently choose $x,y,w$ or $u,v,l$ with equal probability. Start with the ordinary maximum above. Retain surviving star points, $e_j$ and $z_{jr}$. For each assigned tip retain it if present. If deleted, replace it by its assigned root $r$ precisely when $r$ belongs to the chosen triple and **both** $r,r^*$ survive. This is an injection into different unselected labels.

Before accounting for lost witnesses, there is no triangle or ambient bare pair. Inserted roots are independent. At an inserted root the contacts among selected $z$ points are the two on its crossing, and its star contacts are on the same crossing. Its only possible selected pool neighbour is the other assigned tip of its paid pair, because its own tip was deleted. That other tip sees none of these crossing contacts. This uses the distinct assignments within a pair and the fact that mates on a crossing come from different paid pairs. No selected star point sees an available finite nonroot. The following list accounts for **all** selected edges and their intrinsic support.

* A spoke from an inserted root to a star point or to one of the two crossing $z$ points has the surviving witness $r^*$.
* The pair $z_{jr},t_{jr}$ has witness $d_{jr}$. If this witness was deleted, drop the selected tip if necessary. A deleted $d_{jr}$ costs at most $1/9$ in expectation.
* For a spoke from an inserted root $r$ to the other selected tip $t$ of its pair, there are three distinct witnesses $z_{ir}$ with $t_{ir}=t$. If all three were deleted, drop $t$, charging one third to each witness. Each $z_{ir}$ serves just one such root-tip combination, so its total expected charge, including its own possible absence, is at most $1/3+1/9=4/9$.

Dropping selected points in this count does not remove them from the graph used for support. A deleted star vertex costs at most $4/9$ since its type contains at most four ordinary indices. A deleted $e_j$ costs at most $1/9$. Every deleted point **outside** the six roots and $P_9$ therefore costs strictly less than half a unit in expectation, including points with zero charge.

For each paid pair $i$ let $b_i$ now denote the number of deleted points of its pool, between zero and three. Let $i(r)$ be the paid pair at $r$. Put $h_r=1$ if the crossing of $r$ has a deleted endpoint, zero otherwise. Write $d$ for the number of deleted roots. The probability of a missing tip in slot $r$ is $b_{i(r)}/3$. Conditional on that event, the probability it goes unreplaced is $(1+h_r)/2$. Hence the remaining expected loss is
$$
 \sum_r\frac{b_{i(r)}(1+h_r)}6
 =\frac13\sum_i b_i+\frac16\sum_r h_r b_{i(r)}
 \le \frac12\left(\sum_i b_i+d\right).
$$
Indeed $\sum_r h_r b_{i(r)}\le2\sum_i b_i$ and also $\sum_r h_r b_{i(r)}\le6d$. Averaging these two bounds gives the inequality.

For equality every pair with a deleted pool point must have both crossings hit. Every hit crossing must have exactly one deleted root and both incident pools entirely deleted. Because the three paid pairs form a cycle under the crossings, the only nonempty equality case without other deletions has **all nine pool points and exactly one root per crossing deleted**. In this case use the special $E$ itself. Its $C-3$ points avoid the deletions and remain intrinsically safe, since its only needed witnesses are omitted block points and the old $z$. This beats $C-12/2$.

In every other case the expected loss is strictly below $|F|/2$, so some choice attains the claimed strict inequality. This proves the theorem for arbitrary vertex deletions, independently of the finite checks.

### Scope and remaining obstruction

The examples still fail global mark minimality for a simple reason. Take an unassigned vertex of a type containing 0. Its only marked spokes are to $x,l$ and the sole witness of its spoke to $l$ is $x$. Erase its spoke to $x$. The other spoke becomes bare and every output safe set lifts. This is a strict same-order decrease even though no isolated-matching replacement works. In particular avoiding the matching repair alone does not imply rigidity under partial signings of the **whole** graph. Coexistence in a genuine minimum-marked first failure remains open. No Ramsey endpoint is inferred from the orders here.

### Deterministic checks

Run `python -B matching.py` in this directory with Python 3.13.4 and the pinned controls. The following output uses two extra tips.

~~~text
loss profiles 4096 nonempty equality cases 8
seed cap 55 copies 60 order 331562 cap 120295 guarded 120296
types 330 outside 807 traces 27 replacement checks 144
~~~

The program keeps individually assigned vertices separate and represents unused independent twins of a type by a single weighted vertex. It checks the seed cap, clique exclusion, minimum prices, allowed contacts and star weights, initial link moves, both supported paths, all 27 omissions and all subsets of both alternating triples for each ordinary star. The loss calculation checks the $4^3$ pool counts against every root deletion mask. The arbitrary-deletion proof above supplies the quantifier over all other vertices. The large cap and guard output are calculated from the proven formulas. This is a structural construction with Python controls, with no new Lean compilation.

## 14. A globally rigid example without a matching repair

**Answer under the local hypotheses.** Yes. For every $h\ge0$ there is a finite host with $J=\varnothing$, one tip of each type and both alternating paths, admitting sequences of $h$ nonempty exterior link erasures. For **every** sequence, write $G'$ for the input with just those erasures. Then all the following hold together.

1. The two paths retain their common witness. Every legal independent-row guard of §3 has output cap exactly $C+1$. On one exterior maximum missing the four selected rows there are simultaneous disjoint records for $a,s,t$, using the cheaper test for $t$.
2. $S(G')=C$ and $S(G'-F)>C-|F|/2$ for **every** nonempty vertex set $F$. This excludes every isolated-matching repair of §11, with marks recomputed.
3. **No nonempty global partial signing exists on $G'$**. Here a partial signing assigns signs to a subset of marked edges and every triangle it touches must contain both signs. The quantifier is over the whole host, including the six roots and the hub.

The examples need not minimize marks among all graphs of their order and cap. We use the edge Folkman existence theorem in §10, with no claim to have computed a minimal Folkman graph. The finite part of the construction and its checks are in [rigid.py](rigid.py).

### Why rigidity now extends across the roots

The construction will make every marked edge with two nonroot ends unsigned in any partial signing. The hub counts as a nonroot. Here is the additional argument needed at the six roots.

For each root $r$ let $T_r$ be the five tips of its paid pair. In the link of $r$ restricted to nonroots, all of $T_r$ lie on the same side of one connected bipartite component. Indeed they are independent and one distinguished tip has a common link neighbour with every other tip. The other nonroot contacts are independent off $T_r$. Through a link edge, unsigned on its own, the two spokes must either both be unsigned or have opposite signs. Therefore the spokes to $T_r$ have a common value $b_r\in\{0,+1,-1\}$, and a nonroot contact adjacent in the link to $T_r$ has value $-b_r$.

At each crossing $rr^*$, all four combinations of those two kinds of contact occur among its tips, with the stated adjacency for every second kind. Thus the crossing sign $c$ has to work with **all** rows
$$
 (\pm b_r,\pm b_{r^*},c)
$$
with independent sign choices. If any entry is nonzero, choose the signs to make all nonzero entries agree, impossible. Consequently the crossing edges and these spokes are unsigned. Each remaining marked spoke has its other end on the crossing, so the crossing triangle forces it unsigned too. Each paid edge is then unsigned by its hub triangle. This proves global rigidity once the nonroot edges are handled.

### The 144-point core

Use numerical labels as in `core()`. The six roots $0,1,2,3,4,5$ are $x,u,y,v,w,l$, with the cycle edges. Join each end of a paid pair to its row of tips below. The last column gives a reserve for each root in the listed order. The neutral labels will be selected in the ordinary stars.

| Pair | Tips | Neutral labels | Reserves |
|---|---|---|---|
| $x,u$ | $6,16,17,18,19$ | $16,17$ | $19,18$ |
| $y,v$ | $6,7,8,9,10$ | $9,10$ | $7,8$ |
| $w,l$ | $6,11,12,13,14$ | $13,14$ | $12,11$ |

The hub is 6, $s=7,t=11,p=15$. Add edges from each left entry to every right entry.

~~~text
 7   4 13
11   3 9
 8   1 16
12   0 16
18   2 5 9 13
15   1 3 4 9
20   1 16 18
21   0 16 18
22   16 18 20 21 23 24
23   1 2 16
24   0 5 16
~~~

The two paths are $23,16,20,18$ and $24,16,21,18$. Point 22 witnesses all their edges in the exterior. Point 18 sees both crossing partners $y,l$ and 16 misses both.

Start a fixed set $P$ with $15,24$. In the following rules use fresh consecutive labels and keep all old edges.

* For each root in numerical order, take the first neutral point of its pair. For each other tip of that pair in numerical order add a vertex on the root, the first neutral point and that tip. For each crossing $xl,uy,vw$ in that order add a vertex on both roots and the second neutral point of each of their paid pairs.
* For each $i=6,11,12,13,14$ in order add a triangle $c_i,d_i,e_i$. Join the first two points to $17,i$ and the third to 19. For each triangle point add a vertex on that point and $1,2,16$. For $i=6$ add $c_6x,d_6w,d_6\,13$. Otherwise for each of $c_i,d_i$ add to $P$ a separate new label on that point, $i$ and the two ends of $xl$ (use $vw$ instead for $i=12$).
* List in increasing order the 54 nonroots so far outside $P$, the five triangles and $\{6,11,12,13,14\}$. For each listed $v$ add to $P$ one new vertex on $v$, a crossing and an extra tip. Try $xl$ with extra tips $16,17,19,11,13,14$ in order, then $vw$ with $8,9,10,12,13,14$. Take the first choice with $v$ missing both crossing ends and distinct from and nonadjacent to the extra tip.
* For each point of $P$ seeing $v,w$ (here $v$ is root 3), consider the lists $(8,9,10)$ then $(12,13,14)$. If the point misses a list entirely, join it to the first entry with no common **nonroot** neighbour with it. This provides support after losing either end of $vw$ in the deletion proof.

The finite checks verify that the choices exist, $|P|=64$, $P$ is independent and contained in $B\cup H$, and the 54 last pairing edges are bare. They check clique exclusion on every edge, the minimum prices by the §5 method, the bare spoke, all four combinations at each crossing and the link incidences required above. The core row union has size 20 and the paid nines delete exactly labels 0 through 14. The only private tips at $vw$ are 7 and 11.

## 15. Completing the graph

### Nine ordinary choices

For $j=1,\ldots,9$, for each of the 132 core nonroots other than the six neutral labels, add a distinct helper adjacent to just that nonroot at this step. Denote these sets by $U_j$. For each root $r$ add $z_{jr}$ adjacent to $r$, its reserve $b(r)$ from the table and one neutral point $t_{jr}$ of its pair. In odd choices assign the two neutral points in order to the two roots and in even choices interchange them. The notation $b(r)$ denotes a vertex, independent of the sign variable $b_r$ above. Set $Z_j=\{z_{jr}:r=0,\ldots,5\}$.

### Two classes and the nonroot edges

Use two temporary representative points $B_*,H_*$ on the respective rows
$$
 \{x,l,19,11\},\qquad \{v,w,8,12\}.
$$
They are independent. They will be replaced by independent classes. In particular the new neighbours at $xl,vw$ have **both** their root spokes linked to paid tips. This prevents the single-spoke edit of §13.

Add $h$ disjoint new triangles. On the three sides of each attach respectively 7, 9 and 10 as common neighbours, one per side. These three labels are independent. There are no other contacts at these triangles before the next step.

Take an edge-minimal $K_4$-free edge-Ramsey graph for triangles as in §10, denoted $L_*$, and fix one of its edges. Use the following two rounds of attachments, always identifying just the distinguished edge and otherwise using fresh vertices.

1. Along each currently marked edge with two nonroot ends attach $L_*$, **except** for the three sides of each of the $h$ new triangles. This includes the edges from their corners to the private labels. It includes the marked edges from the temporary representatives to nonroots.
2. For each first-round copy with a base endpoint outside the exterior (labels 6 through 14), attach $L_*$ along every edge of that copy having both ends in the exterior. These second-round copies lie wholly in the exterior.

No new clique of size four can span a gluing, and no old bare edge is promoted. In particular the helper edges stay bare. The added triangles are attached to independent private labels each seeing just two of their three corners. As in §10 any signed edge in an intact copy would restrict to an impossible partial signing there. The three sides excepted above are also forced unsigned by their triangles with private labels. This reasoning will still apply if one side is removed.

### Replacing the representatives and specifying all remaining contacts

Use the eleven indices, four-subset types, complete joins between disjoint types and stars $K_i$ of §12. Let $N$ be the number of points outside the types, counting one final vertex $f$ below but **excluding** the two representatives. Choose any even $W_*>4(N+200)$. Give each type $W_*$ points. Make a list by repeating $1,\ldots,9$ eleven times then appending 10, and repeat this whole list three times. Split into 100 successive triples. For each triple add one vertex to the type formed by that triple and 0. Thus
$$
 |K_0|=120W_*+100,\qquad |K_j|=120W_*+33\ (1\le j\le9),
 \qquad |K_{10}|=120W_*+3.
$$
Split each type containing 0 as evenly as possible between $B_*,H_*$. Replace each representative by its entire class of independent twins, including its contacts in all attachments. Add the type joins. Type vertices outside $K_0$ have no neighbours in the finite part.

Require the following exclusions, using bare edges.

* Each helper or $z$ of choice $j$ is forbidden at every index except $j$.
* All fresh vertices of the two attachment rounds and all $3h$ corners are forbidden at every index.

For each such point $b$ and each forbidden index $i$, take a separate unused point of $K_0$ whose type contains $i$ and avoids the allowed index if any. Choose its class so it has neither adjacency to $b$ nor any common neighbour with $b$ before adding these exclusions. Join it to $b$. All requests can use distinct points. Here are details of feasibility.

* A helper or $z$ misses at least one of the two representative rows in its neighbourhood, as checked in `template()`. Corners miss both rows except that a corner may see 7, which is in neither row.
* Before attachment no marked nonroot edge runs between $\{B_*,19,11\}$ and $\{H_*,8,12\}$. This is checked on the finite template, and the added corners have no such contact. In either round each copy therefore meets at most one of these two sets. For the second round this follows by containment of its base in the parent copy. For a fresh vertex choose the opposite class to the one its copy meets, either if neither. If it is also a base vertex in the next round, its new neighbours belong to that same parent construction and cannot create a contact to the opposite class. No fresh point sees a root.
* The eligible types exist by filling out four indices. For a given point and chosen class use distinct eligible types for distinct requested indices if desired, or collapse repeated requests for the same type and class. In fact for each type and class at most $N$ points are needed after collapsing, less than its supply. Previously added edges cannot introduce a common neighbour because the entire star is independent and an assigned star point is used only once.

Finally $f$ sees precisely $K_0\cup P$, an independent set. It gives every selected $H,B$ pair a common witness, and is excluded whenever all types of any star are touched.

The type joins are bare. Three disjoint four-sets do not fit, and only points of $K_0$ have neighbours outside the types. The new exclusions are bare by construction. Thus any representative copy of $L_*$ extends through a specified twin on any of its edges by choosing that twin as representative. No marked edge escapes the unsigned-edge argument by this expansion. The new root spokes at $z_{jr}$ see their own tips, and the representative spokes see the corresponding reserves. They meet the link requirements of §14. The extra spokes preserve the old minimum rows, since each new neighbour is adjacent in its root link only to an own tip or the already covered crossing partner, and old marks have not changed. The new graph has order $330W_*+100+N$.

### Erasures and rigidity in the same graph

Every marked exterior edge except the $3h$ sides belongs to a copy wholly within the exterior. Indeed an edge from an incomplete first-round copy is covered by the second round. For each edge of an intact copy the link component at either endpoint containing the other endpoint must be nonbipartite already in that copy. Otherwise opposite signs on the spokes of that component would give a nonempty partial signing there. The component is nontrivial since every copy edge is in a triangle. Consequently a first link erasure touching such an edge is impossible.

In the exterior the only common neighbour of the endpoints of a free side is the third corner. At each corner the two other corners form a separate two-point link component. Thus one can erase any single side per triangle, after which the two remaining sides are exterior-bare. There are $4^h$ reachable edge sets. In the **whole** graph each surviving side is still forced unsigned via its private witness, since both edges to that witness remain in intact first-round copies. All other marked nonroot edges remain protected too. The argument of §14 therefore proves absence of global partial signings at every stage. This distinguishes an exterior link erasure from an erasure in the whole host.

## 16. Caps and simultaneous records

Write $C=120W_*+177$. The intersecting-family proof in §12 applies unchanged. A safe set touching at most 119 types has size at most $119W_*+100+N<C$. Otherwise it touches all 120 types of some star, excluding $f$. Charge each selected forbidden finite point to its own omitted neighbour in that star. This is injective, so we may discard those points in the upper count.

In the special star, neither representative class can be missed in a violation, since losing even half a basic type costs more than $N$. Hence $xl$ and $vw$ cannot be taken in full. Only the 144-point core remains to count. The budget is
$$
 64+10+3=77.
$$
The 54 bare pairs use at most 54, with their $P$ ends counted in the 64. For each of the four nonhub blocks, its triangle and two dedicated $P$ points use at most four. This still holds including its label $i$: selecting $i$ allows at most one of each of the pairs consisting of $c_i$ or $d_i$ and its dedicated point, plus $e_i$. These charges pay for all four tips of $wl$ other than the hub. The remaining fixed points are 15 and 24.

The hub block itself uses at most two. With 15 absent its spare unit pays for a fourth root or hub. With 15 present, $u$ is forbidden. Four roots and hub in total now require $a,x,y,w$, since $xl,vw$ are forbidden and the hub restricts selected roots to an independent set on the cycle. The triangles through $ax,aw$ then exclude $c_6,d_6$, saving one. This proves the special bound.

At ordinary index $j$ the 132 helper pairs use at most 132. The other points are in the six disjoint triangles $\{r,z_{jr},t_{jr}\}$, giving 12 more. At 10 at most the 144 core points are available. These bounds prove the cap at every stage, without projecting a whole-host selection through an exterior erasure. Equality holds for each ordinary star together with $U_j,Z_j$ and all six neutral tips. The selected $z$–tip pairs have witnesses in their attached copies. The only reason they required a copy is that the root witness could be absent after a later vertex deletion.

### Every guard

Let $E$ consist of $K_0,P$ and any two points per block. Its size is $C-3$. Within each block edges have an omitted witness, and each selected marked edge with two nonroot ends in the exterior has a witness in an attached copy in the exterior. The finite trace check verifies that no triangle or bare edge occurs. The special star is isolated on this selection. It accepts $y,l,v$ back in the input. Both paths in §14 retain every support.

As in §7 use sites $0,6,12,14$. Every point in $K_0\cup P$ belongs to $B\cup H$. Every block point sees $A$ and $Q$, since it sees its own new $uy$ point and 17 or 19. These contacts persist. Only site 0 can meet a block, and only in one point. Omit that point, making an arbitrary omission in untouched blocks. Thus **one** $E$ works against the four rows for every legal extension. It gives output size $C+1$, also an upper bound by the original profile. The three disjoint records are a selected $c_6$ or $d_6$ for the hub, the bare contact 90 for $s=7$, and a selected $c_{11}$ or $d_{11}$ with its dedicated point for $t=11$. The last pair is supported in the exterior by its attachment. This proves all simultaneous inequalities, including the cheaper one at $t$.

## 17. No matching repair, even after erasures

Fix any nonempty $F$ in the current whole host. Choose $j$ uniformly from the nine ordinary indices and independently choose one alternating triple of roots with equal probability. Start with the ordinary maximum. Keep surviving star points, helpers, $z$ points and neutral tips. For each deleted neutral tip insert its assigned root $r$ if the root is in the chosen triple and **both $r$ and its reserve survive**.

The inserted roots are independent. Their selected star contacts and their own $z_{jr}$ have the reserve as witness. The only other neutral contact of an inserted root is the tip assigned to its paid mate. That tip misses the selected star and the inserted root's $z$ point. Thus no new triangle occurs. For intrinsic marks the remaining charges are as follows.

* For a selected $z$–tip pair use a fixed fresh common neighbour in its first-round copy. If deleted, drop the tip as needed. Such a witness can cost at most $1/9$ in expectation. These witnesses are distinct and the edges to them survive every exterior erasure in the construction.
* For a root spoke to the other neutral tip of its pair use the four or five $z_{ir}$ assigned to that tip over the nine choices. If all are deleted, drop the tip and charge at most $1/4$ to each such witness. Each $z_{ir}$ serves only one root-tip combination. Its total cost including its own absence is at most $1/9+1/4<1/2$.

A deleted helper costs at most $1/9$, a deleted star vertex at most $4/9$. All deleted points outside the roots, neutral tips and reserves therefore cost strictly less than half a unit each. Dropping a point from a selection does not delete it from the graph supporting the remaining edges.

Each deleted neutral tip costs half a unit in expectation from the alternating triple, plus the possible failure of the root or reserve test. For fixed $j$ that additional expected cost is at most half per missing root or reserve, since each belongs to just one slot. Hence the expected loss is at most $|F|/2$. For equality there must be no deletions outside these 18 points, at most one deletion from each root-reserve pair, and **both neutral tips** of a paid pair must be deleted whenever a root or reserve there is deleted. The last condition uses the interchange of assignments between odd and even choices.

If $|F|>6$ the intact special $E$ already beats $C-|F|/2$. Its edges keep their nonroot witnesses, since the only deleted nonroots in this equality case are pool points or reserves and the fresh copy witnesses remain. For smaller equality cases take those of $x,y,w$ that survive together with their crossing mates. Each represents a different crossing. They return to $E$ using only the hub and crossing mates as spoke witnesses, as checked in `rigid.py` even with all twelve neutral and reserve labels absent.

If $d$ roots are deleted, this triple gives at least $3-d$ returns. For $d=0$ this suffices. For $d=1$ equality requires two deleted neutral points too, so two returns suffice. For $d=2$ and $|F|\ge5$ one return suffices. Three deleted roots would require four deleted neutral points and hence $|F|\ge7$. The only outstanding cases delete both roots of one paid pair and both of its neutral tips. The following two returns beat the required bound in each case.

| Deleted | Return | Support if the crossing mate is absent |
|---|---|---|
| $x,u,16,17$ | $y,v$ | $y$ has no contact in $E$, and $yv$ has the hub |
| $y,v,9,10$ | $x,w$ | the added second-list contacts at $P\cap H$, and 12 at $H_*$ |
| $w,l,13,14$ | $y,v$ | the first-list contacts at $P\cap H$, and 8 at $H_*$ |

These checks use the special support step in §14. In every case some selection loses strictly less than $|F|/2$. This proves the matching assertion for all $F$.

### Scope

This resolves coexistence of the listed tests on local hosts. The first-failure order and global optimization remain essential. For example even these hosts admit a same-order strict decrease by replacing the graph entirely. Use as many disjoint copies as fit of the circulant on 13 points with differences $\pm1,\pm5$, leaving fewer than 13 isolated vertices. It is triangle-free with independence number four (checked by enumerating subsets below). Its resulting cap is at most $4(330W_*+100+N)/13+12<C$ by the choice of $W_*$. This last observation only separates global optimality from the local tests.

### Reproduction and dependencies

Run `python -B rigid.py` here with the pinned inputs. The output on Python 3.13.4 is

~~~text
core 144 fixed 64 excluded 54
traces 243
ordinary pairs 132 replacement checks 144
small nonempty equality cases 423
~~~

The script enumerates the $3^5$ block omissions, all nine choices with every subset of each alternating triple, the 27 possible crossing sign triples and the small equality masks. The two representative vertices stand for whole independent classes. For the finite trace tests one never-selected witness per marked nonroot edge models a fresh common neighbour of the corresponding copy. This suffices for the support check only. Rigidity and existence of the copies use the paper proof and the [edge Folkman theorem cited in §10](https://rucinski.home.amu.edu.pl/tra/zima11/DR.pdf). The script does not search for or instantiate a Folkman graph. There is no new Lean compilation.

## 18. What changes at a first failure

**Status.** I do not have a proof or a counterexample for coexistence at a genuinely minimum-marked first failure. There is a stronger necessary condition, using the order part of that hypothesis, which **rules out every example of §§14–17**. It also forces two further short alternating paths, one on each price-nine remainder, and odd walks at both private tips on the original $D$. The even steps must occur in actual maximum safe selections. Merely having surviving triangle witnesses is insufficient for this test.

Assume the standing first-failure hypotheses of §1, $J=\varnothing$, $L=\{t\}$ and $Y=\{s\}$. Throughout §§18–21 write
$$
 q=C-3,\qquad R_j=G-X_j,\quad R_k=G-X_k.
$$
These subscripts distinguish the two single-row remainders from the old three-row exterior $R$. The two nines and their unique active crossing give $\Delta_2=8,\Delta_3=13$ by [MixedRows §2](../../JointRepair/MixedRows.md). Thus
$$
 |R_j|=|R_k|=M(q+1),\qquad |D|=M(q)-1.
$$
These statements use the pinned gain bounds, not a classification of lower-cap extremizers.

### An avoidance condition on the same exterior

Let $D'$ be the current graph on $D$ after **any** sequence of link erasures as in §8. Write $\mathcal E$ for its intrinsic safe $q$-sets. Every such set meets $H$, since otherwise it accepts all four paid roots in $G$. All safe sets of $D'$ have size at most $q$, by lifting and returning $y,l,v$.

**Proposition.** No two disjoint independent sets of $D'$ can both meet every member of $\mathcal E$. In particular, for every independent $I$ disjoint from $H$ there is a member avoiding $I$. This includes $I=B$, $I=D\cap N_G(l)$ and $I=D\cap N_G(y)$ separately.

Indeed add two adjacent sites with those two independent, disjoint rows. All new edges are bare. A violation of cap $q$ must use exactly one site and a member of $\mathcal E$ avoiding its row. A violation exists because the graph is $K_4$-free of order $M(q)+1$ and $q<C$. Now use $H$ as one row. The three example rows are independent by the paid-pair properties, remain independent after erasures and miss $H$.

In particular **every independent transversal** $I$ of $\mathcal E$ gives a graph of order $M(q)$ and cap $q$ on adjoining one site on $I$. For the lower bound on its cap apply the proposition with the other row empty. In particular the family of these transversals is intersecting, and any transversal, independent or not, has size at least $\Delta_4-14\ge4$ because removing it leaves intrinsic cap at most $C-4$ and order $n-15-|I|$.

A direct consequence on one and the same $E\in\mathcal E$ avoiding $D\cap N_G(l)$ is useful. Choose any private tips of $wl$, including tips not seeing $v$. Allow $x$ as an additional label precisely when it misses every chosen tip, since otherwise there is a triangle through $xl$. For each chosen label count as records its bare contacts in $E$ and the pairs of its neighbours forming an edge in $E$, using $G$. For every such choice of $b$ labels, at least $b$ deletions are needed to hit the records. Indeed $y,l,v$ return, and the tips are independent, see $l$ on marked edges, and lie outside $X_j,X_i$. There is no crossing conflict through $l$ on $E$, and the other paid contacts and possible chord are covered as in §2. Delete the hit and return all chosen labels. At $x$ alone the only possible record is a supported pair from $Q$ to $R\cap N(x)$ since $x$ misses $p$. Thus a maximum missing even the whole old $l$ neighbourhood must use such a pair, and on that selection **every** private tip of $wl$ has its own bare or pair obstruction. The same argument on missing $N_G(y)$ uses the private tips of $yv$ and $u$, now counting the bare singleton $p$ at $u$ as well.

### Why the preceding globally rigid family fails

In §§14–17 let $B_*$ be the entire first representative class. It lies in $B$, so the proposition would require an intrinsic safe set of size $C-3=120W_*+174$ in the exterior avoiding $B_*$. This is impossible for **all** the erasure states of that family.

Use the §16 occupied-type count. At most 119 types cost at most $119W_*+100+N$, too few. At 120 types the special star has lost at least half a basic type by omission of $B_*$, again too few. At star 10 the excess over $120W_*$ is at most $3+144$. At any ordinary star it is at most
$$
 33+132+2+6=173.
$$
Indeed the omitted-point charges for forbidden finite points are unchanged, and the 132 helper pairs still contribute at most 132. None of the six roots remains and only **two** of the six neutral labels are in $D$, leaving these two and the six $z$ points. The helper edges and the charges are bare in the exterior. Thus the adjacent sites on $H,B_*$ give a strict order contradiction at a first failure without a wholesale replacement of the host. This argument depends on the first-failure order equation, which the examples themselves do not have.

## 19. A maximum-set version of the alternating path test

Call an intrinsic safe set of size $m$ a top in this section. Let $K$ be a graph of order $M(m)$, $m<C$, of intrinsic cap at most $m$. Take a contact set $V$ inducing a triangle-free link $L_0$ in $K$. Assume that after adding a new vertex on any subset of $V$, every safe selection **omitting the new vertex** has size at most $m$, with all marks recomputed. It is enough that every promoted old edge has an ambient witness and the old cap argument works with those ambient marks.

Let $F\subseteq V$ be independent. Suppose every top in $K$ avoiding $F$ contains both ends of some edge of $L_0$. The following stronger condition is necessary.

* For every independent $X$ between $F$ and $V$, put $Y_X=N_{L_0}(X)$. There is a top $E$ missing $X$ such that **all** its selected link edges meet $Y_X$ and there is at least one such edge. Every selected point of $V\setminus Y_X$ must have a neighbour in $V\setminus Y_X$ in the link, whether or not that neighbour is selected.
* There is an odd walk between forced points, with every even step contained in a top missing $F$. In a bipartite link this can be taken to be a simple path, with **distinct** tops for its even steps. Each such top omits both endpoints of the path.

**Proof.** Attach the new vertex to $U=V\setminus Y_X$. The graph has no four-clique and order $M(m)+1$. An intrinsic safe set of size $m+1$ is forced by smaller-cap comparison. It uses the new vertex. Its remaining $m$ points form a top already in $K$, since any pair newly marked by the site cannot be selected with it. Spokes to $X$ are bare. Any link edge selected has an end outside $U$, and a selected contact in $U$ cannot be isolated there. This proves the first assertion.

Start with $X=F$, and store an empty walk at each forced vertex. Take such a top. Choose a selected link edge $bc$ with $b\in Y_X$, and take $a\in X$ adjacent to $b$. If $c\notin Y_X$, add $c$ to $X$, storing the walk to $a$ followed by $a,b,c$, with this top certifying $bc$. Independence persists. No subsequent top can be this one because $c$ is now forbidden. When $c\in Y_X$, choose $d\in X$ adjacent to $c$ and concatenate the walk to $a$, the segment $a,b,c,d$, and the reversed walk to $d$. The process has to stop since each continuation adds a point. This proves the odd-walk claim. In a bipartite link the two stored walks are on opposite sides at their even positions, so cannot share a stored extension. Their certificates and the last one are distinct. Repetitions can be removed in even-length segments without changing step parity. Since the forced set is independent, the path has length at least three. $\square$

An extra independent set anticomplete to $V$ may be attached to the site as well, whenever the same cap argument holds. This forces all these tops to miss that set. For a bare row in the first assertion there is no issue with promotion. For marked rows one cannot automatically start with an arbitrary erasure of $K$, since the site might re-mark a spoke on which the lifting argument depended.

## 20. Six applications at the first failure

Use unedited graphs in the marked-row tests below. All six applications use §19 on an **actual** remainder or on the specified one-site extension. In particular they do not replace a remainder by a triangle-free Ramsey maximizer.

### The two arms

Adjoin to $D$ a vertex $h_*$ with row $H$, obtaining $K$ of order $M(q)$. It has cap at most $q$ since $y,l,v$ return and using $h_*$ permits $w$ too. Apply §19 at $m=q$ for $r=x,u$ with
$$
 V=D\cap N_G(r),\quad
 F=(D\cap T_{rc})\cup\{z\in D:rz\text{ bare in }G\},\qquad
 (r,c)=(x,l),(u,y).
$$
Promoted edges are witnessed by $r$ and the old spokes at $h_*$ stay bare. If a top misses $F$ and uses no link edge, return also $r$, contradicting the cap. This uses the chord rule and the fact that no tip of $vw$ in $D$ sees $y,l$. The link is bipartite on $Q$ and the other contacts, with $p$ isolated at $u$. Consequently the paths of [Guard §2](../../JointRepair/Guard.md) must have length 3, 5 or 7 with the stronger certificates of §19. Their even edges are supported in $D$, since both endpoints cannot be in the independent $H$. Each certificate projects either to a $q$-set in $D$ meeting $H$, or a $(q-1)$-set there missing $H$.

### The two private tips

Use the same $K$ and $m=q$. For $(b,c)=(t,l),(s,y)$ take
$$
 V=(D\cap N_G(b))\cup\{h_*\},\qquad
 F=\{h_*\}\cup(D\cap T_{bc})\cup\{z\in D:bz\text{ bare in }G\}.
$$
The site on $H$ is isolated **in this link** since $b$ misses every member of $H$. The other forced points are independent by clique exclusion and bareness. Promotions in $D$ have witness $b$, and no edge of the old site is promoted. A top missing $F$ lies wholly in $D$. If it has no link edge, return $y,l,v,t$ or $y,w,l,s$ respectively. In the first case $t$ lies off $X_j$, and the possible common contacts with $l$ were forced out. The second uses $s$ off $X_k$ and forces out common contacts with $y$. The chord $yl$ if present has only tip $a$.

Thus at **each** private tip there is an odd walk in its link on $D$ between points of $D\cap T_{bc}$, possibly with the same start and end. The other forced points are isolated. Every even step belongs to an intrinsic $q$-set on $D$ missing **all** the indicated bare contacts and common contacts with $c$, and meeting $H$. In particular each private tip has a common contact with its own outer root in $D$ that has a neighbour in this link. If the link is bipartite, the two ends must be different. This is a rank-based obstruction even when the independent-site quartet test fails.

There is also an opposite kind of maximum. Attach the site on **all** of $V$ instead. Again a $(q+1)$-set is forced, using the new vertex, hence missing $h_*$. Its old part $E$ is a $q$-set on $D$ meeting $H$, and $E+b$ is intrinsically safe on $D+b$ by copying the site. Thus $E$ must meet $T_{bc}$ by the corresponding quartet. For $b=t$, trying $x,y,v,t$ forces an edge from $Q$ to $(E\cap R)\cup\{t\}$ in the $x$ link on $E+t$. Indeed $x$ misses $p$, and its contacts off $X_i$ are independent and marked. For $b=s$ use $u,w,l,s$ and obtain either $p\in E$ or an edge from $Q$ to $(E\cap R)\cup\{s\}$ in the $u$ link on $E+s$. This follows from the same row check, now retaining the bare-spoke exception. An edge to the private tip here need not be supported on $D$.

### Two further short paths on the single-row remainders

For the first orientation take $K=R_j$, $m=q+1$, $r=w$, $b=t$ and $c=l$. For the other take $K=R_k$, $r=v$, $b=s$ and $c=y$. In both cases use
$$
 V=K\cap N_G(r),\qquad F=K\cap T_{vw}=H\cup\{b\},
$$
identifying a graph with its vertex set in intersections. The equality for $F$ uses the singleton hypothesis and the exact private memberships. Indeed the extra labels of the opposite row are the two remaining roots and its four private labels. Of those only the private own-pair tips seeing the crossing can be common neighbours. In the first orientation $x,l$ cannot see both $v,w$, and an exclusive at $l$ misses $w$. In the second $u,y$ cannot see both, and an exclusive at $y$ misses $v$.

The paid pair returns to any ambient-safe selection of $K$, so the promotion test holds with witness $r$. All spokes at $r$ are marked by its unit cost. A top avoiding $F$ with no link edge accepts $r$ as well, impossible. The link has shores $T_{rc}\cap K$ and its complement in $V$ by that same unit cost, since the opposite crossing root is absent. The forced points on the first shore consist of just $b$, and on the other shore they are $H$. Therefore there must be a simple odd path
$$
 b\longrightarrow H
$$
of length 3, 5 or 7, with a distinct intrinsic $(C-2)$-set on **this single-row remainder** missing $H,b$ for each even step. The length bound uses at most four private tips on the first shore. In particular each arm of the nine-nine crossing needs at least one further private own-pair tip.

There is a complementary forced maximum here too. Put $O=V\setminus T_{rc}$. For **every** independent extension $I\supseteq O$ in $K$, add a site on $I$. It forces a $(C-2)$-set $E$ in $K$ avoiding $I$. Every such maximum contains $b$, since the remaining contacts at $r$ are independent and the only possible crossing obstruction is $b$. Thus $E$ avoids $H$ and contains $b$. The set $E$ with the paid pair and $r$ added has size $C+1$, no bare edge and **exactly one triangle**, $vwt$ or $vws$. Also $E-b$ must contain a label outside $D$, since it has size $q$ and misses $H$, while ambient-safe sets on $D$ missing $H$ have size at most $q-1$. These maxima are not asserted to coincide with the even-step certificates.

## 21. Boundary and checks

At a genuine minimum-marked first failure, the earlier guard and transversal conclusions are already necessary. The new restrictions use **smaller-cap induction**, once the exact row costs and gaps have been obtained. They explain why the previous construction, even with global signing rigidity and the strict matching bound, does not extend to the first-failure order. The missing step is to rule out the simultaneous maximum families of §§18–20 or construct a genuine first failure. The forced sets may change with the site row. No argument here identifies all their witnesses on one selection.

Run `python -B saturation.py` from this directory. Output with Python 3.13.4 follows.

~~~text
five-point link tests 9796 blocked 552
ordinary excess over 120W at most 173 required 174
~~~

The control enumerates all labelled triangle-free links on five points and all subgraphs designating possible pair records, with forced sets $\{0\}$ and $\{0,1\}$ when independent. For the abstract family of forced singletons and designated pairs missing the forced set, it compares direct enumeration of all contact rows, the growing-walk algorithm and the pinned closure. It also checks the numerical offsets of §18. These are small algorithm controls only. The order implications and all six applications are paper proofs. No new Lean compilation or fixed-order Ramsey exclusion is claimed.
