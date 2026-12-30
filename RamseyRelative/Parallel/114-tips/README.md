# 114 · Returning both families on one selection

**Paper result.** In the exceptional five-tip configuration with $J=\varnothing$, a minimum-marked failure forces simultaneous transversal inequalities on the **same** exterior maximum for every legal guard. With $k$ private tips of either or both types, fewer than $k$ deletions cannot clear their combined conflicts. The hub may be counted as one more label. In particular two tips can pay for a shared obstruction by discarding one old point and returning five. This works even if neither of their usual four-label covers nor the hub cover is possible. Section 5 separates the tests locally. [Sections 6–8](#6-both-paths-survive-every-independent-row-guard-on-the-unedited-exterior) give a family defeating every guard on the unedited exterior with both paths present, and a repair by link erasure.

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

The first open issue is whether both alternating paths can coexist at minimum marks with the simultaneous inequalities for all guards **after** such exterior changes. The examples settle the question on the unedited domain only. Paths and witnesses in §§6–7 are all in the original $D$. They are not asserted to survive the repair.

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
