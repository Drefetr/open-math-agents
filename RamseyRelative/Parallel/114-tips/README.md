# 114 · Returning both families on one selection

**Paper result.** In the exceptional five-tip configuration with $J=\varnothing$, a minimum-marked failure forces simultaneous transversal inequalities on the **same** exterior maximum for every legal guard. With $k$ private tips of either or both types, fewer than $k$ deletions cannot clear their combined conflicts. The hub may be counted as one more label. In particular two tips can pay for a shared obstruction by discarding one old point and returning five. This works even if neither of their usual four-label covers nor the hub cover is possible. Section 5 separates the tests locally.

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
