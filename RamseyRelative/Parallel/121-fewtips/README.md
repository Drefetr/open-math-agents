# 121 · Four tips on the ten

**Paper theorem.** In the minimum-marked first failure below, at union 20 with four tips, put $H=D\cap T_{vw}$ and $Q=(D\cap T_{ux})\setminus H$. The following incidences are necessary on the **same** $D$.

* For one private exclusive at each end, unless some exclusive is bare at its root and lies in $H$, **each arm** has an edge inside $F_r\cup J_r$ with **both endpoints adjacent to $Q$**. In particular $|Q|\ge2$. The two contacts with $Q$ on an arm are distinct.
* For both at $u$, the pentagon of [Twenty §4](../../JointRepair/Twenty.md) can be chosen with **all four non-$y$ vertices adjacent to $Q$**. Every exclusive missing $y$ also sees $H$. In the pentagon through a common neighbour of the exclusives there must even be a common neighbour seeing both $Q$ and $H$ (possibly different from the one satisfying the support test). Again $|Q|\ge2$.
* In either placement, every arm with no private exclusive except possibly an isolated bare contact in its link has the alternating path obstruction in §4 below. This includes the bare exception on its bare arm.

Here seeing a set means having a neighbour in it. The first two claims strengthen the forced contacts of Twenty. Ordinary adjacency to a guard class need not have support. No placement at 20 is claimed impossible in full. Sections 6–9 give stronger exclusion tests when the double has exactly two unshared tips. Section 8 forces simultaneous old witnesses at union 19 and gives an exchange test for those witnesses. Section 9 describes the transfer to 20.

## 1. Domain and costs

Use [MixedRows §§2–6](../../JointRepair/MixedRows.md) and its first-failure assumptions. In a finite simple $K_4$-free graph a safe set avoids triangles and bare edges (edges in no triangle). At the least failing cap $C$ take $n=M(C)+1$, $S(G)\le C$, minimizing the number of marked edges globally at that order and cap. Here $M(r)=R(3,r+1)-1$, $M(0)=0$. We use smaller-cap comparison only for order, with $\Delta_3=M(C)-M(C-3)=13$ from the two nines. No finite-order computation or extra regularity hypothesis is used. See also [111](../111-synthesis/README.md) for the larger comparison problem.

Take the six neighbours $x,u,y,v,w,l$ of $a$ in cycle order and minimum ambient rows $X_i,X_j,X_k$ for $ux,yv,wl$ of costs $10,9,9$. Put $D=V\setminus(X_j\cup X_k)$, $R=D\setminus X_i$. The paid union has size 15. At total union 20 the only repeated labels are the hub and the six roots. Of the ten places, two are endpoints and four are tips including $a$. Hence $c_u+c_x=4$, with compulsory $y,l$ respectively and $1\le c_r\le3$ by MixedRows §3. Thus $(2,2),(3,1),(1,3)$ give respectively a split and the two reflections of a double. Reopening all five private points gives three tips $T=D\cap T_{ux}$ and the two private exclusives. In particular $Q=T\setminus H$ may be smaller than three.

On $D$ each paid pair returns separately, so its roots have independent marked neighbourhoods there and $H$ misses $N(y)\cup N(l)$. Only $uy,xl,vw,ux$ can have exterior tips among root edges by MixedRows §2. On $R$ both ten roots have independent marked neighbourhoods. Write $s(u)=y,s(x)=l$ and
$$
 S_r=(D\cap N(r))\setminus(H\cup Q).
$$
These sides are disjoint. In $S_r$ let $F_r$ be the bare neighbours of $r$ and tips of $rs(r)$, and $J_r$ the vertices joined to $H\cap N(r)$ by a supported edge. An edge $de$ is supported exactly when
$$
 W(de)=D\cap N(d)\cap N(e)\ne\varnothing.
$$
Use $K_r$ for the edges in $S_r$ supported or internal to $J_r$. These are the definitions of Twenty §2, §4.

In particular for any reopening $R\cup I$ the witness set is the union of its part in $R$ and $I\cap N(d)\cap N(e)$. A sole reopened witness $h$ means the former part is empty and the latter is exactly $\{h\}$. For example the opposite exclusive can alone support a split contact. For $bc$ at one end no reopened tip can support it, since such a tip would complete a four-clique with $u,b,c$. The same exclusion applies to any link edge at $u$ and any proposed witness seeing $u$. Reassigning a point below keeps it in $D$ even when it is the only witness. No support is carried over from a mixed two-row exterior.

## 2. Split placement

Use the two assignments of [Twenty §1](../../JointRepair/Twenty.md). The ordinary guards of [Guard §1](../../JointRepair/Guard.md) at $w,u,x$ are $H,A\cup Q\cup H,B\cup Q$, with $y,l,v$ permanent. For the backup quartet $y,l,v,u$ use $A\cup Q\cup P$ at $u$. Its guard is contained in the common guard of Guard §1 by putting $P$ on sites 0 and 3. Equivalently use Twenty's second assignment, which also gives $H$ to $x$. The classes must be disjoint and individually independent. The verified fifteen sites then preserve order and cap and lose the mark $yv$.

**Reassignment rule.** Enlarge $Q$ by any independent subset of the sides missing $N(Q)$, removing those points from their sides. With all spokes into $H$ marked, it suffices on the remaining sides to have independent $A$ containing $F_u$ and covering $K_u$, and independent $B$ containing $F_x\cup J_x$ and covering the supported edges, restricting all sets to the remaining vertices. Take $P=J_u\setminus A$ on that remaining side. Indeed moved points are guarded at both roots in both assignments. Edges into $H$ at $u$ are covered first by $H$, then by $A,P$ or enlarged $Q$. At $x$ they are covered by $B$ or enlarged $Q$. All other link, bare and root-edge tests follow directly from §1, including shared tips via the alternating $H$ guard. Independence of $P$ is exactly why edges internal to $J_u$ count. Reflection allows either arm to use the backup.

Suppose there is no bare spoke into $H$. On either side deleting the sole possible new exclusive $b_r$ leaves an independent old part. The backup side always works. If $b_r$ is absent from the side or outside $F_r$, take the old part. Otherwise take $F_r$, independent by tip independence and isolation of bare spokes, meeting every edge at $b_r$. On the ordinary side requiring $F_r\cup J_r$, the identical choices with this larger set work whenever it is independent.

Fix either side as ordinary. Thus $F_r\cup J_r$ contains an edge, necessarily at $b_r$. If $b_r$ misses $Q$, move it into $Q$. Otherwise move **all** its neighbours in $F_r\cup J_r$ that miss $Q$, an independent old set. Failure after these moves requires a neighbour $z$ in that union seeing $Q$. The two endpoints cannot see the same tip of $Q$ by clique exclusion at $r$. This proves the split claim. At least one endpoint is in $J_r$. An old endpoint in $J_r$ requires support to a shared tip in $T\cap H$, since both exclusives are now known to be on their own sides and the old link is independent. If $T\cap H$ is empty, $z$ is an old crossing tip and $b_r$ has a supported edge into $H\cap N(r)$ on each arm. In addition MixedRows §5 requires one of the two supported contacts already on $R\cup\{b_u,b_x\}$ in this last case (the partner may be its only witness).

If a bare exclusive lies in $H$, assigning $H$ to its arm covers it ordinarily but the backup above loses it. On that orientation the same ordinary-side moves still suffice for ordinary coverage on the other arm if that arm has no bare spoke into $H$ and no surviving forced edge. With two bare spokes in $H$ even that table misses one. Section 4 gives a smaller-cap replacement test independent of these assignments.

## 3. Both at one end

Reflect to $b,c$ at $u$. By MixedRows §4 both spokes are marked, using the mixed union of 16. By Twenty §4 neither point is in $H$, and at most one sees $y$. The other side is independent, so take $B=S_x$ throughout. Put $U=S_u\setminus\{b,c\}$ and $Z=U\cap N(y)$. All of $U$ is old and independent.

We may also enlarge $H$ by an independent subset of $S_u$ anticomplete to $H$, provided the moved points are marked at $u$ and miss $y$. Indeed they miss $x$ and have no forced crossing at $u$. The first assignment covers them by $H$, and in the backup one must cover their supported edges from the remaining side. Recompute $J_u,K_u$ with the enlarged $H$. This proves the same rule as §2 with those updated sets. The two enlargements can be made together on disjoint sets.

First, each of $b,c$ sees $Q$. Otherwise move that point into $Q$ and apply the single-new-point backup argument of §2. Also **each missing $y$ sees $H$**. If $c$ misses both, move it into $H$. If $b$ misses $y$, take $A=U$ and the remaining secondary contacts are contained in $\{b\}$. If $b$ sees $y$, take $A=Z\cup\{b\}$ and the secondary contacts lie in $U$. These covers work even for newly required edges into the enlarged $H$.

### Neither sees $y$

Here $bc\in K_u$, or $A=U$ works. Thus $bc$ has a witness in $R$ or both endpoints have supported contacts to $H\cap N(u)$, possibly both alternatives. For either endpoint, say $b$, move all of $Z\cap N(b)$ missing $Q$ into $Q$. If none of its $Z$-neighbours remain, take
$$
 A=Z_{\rm rem}\cup\{b\}\cup(U_{\rm rem}\cap N(c)).
$$
No common neighbour of $b,c$ lies in $U$ by clique exclusion. Thus this is independent and covers every remaining edge. Hence there are distinct $z_b,z_c$ in $Z$ seeing $Q$ with pentagon $y,z_b,b,c,z_c,y$ in the link. Distinctness again follows from $bc$.

### Only $b$ sees $y$

Twenty §4 gives a common neighbour in $U$, hence $bc$ is absent. Move all $Z$-neighbours of $c$ missing $Q$ into $Q$. Some $z\in Z\cap N(c)$ must remain, or $Z_{\rm rem}\cup\{b,c\}$ works. Separately move all common neighbours in $U$ missing $Q$ into $Q$. There must remain a common neighbour $t$ with $ct\in K_u$, or take
$$
 A=Z_{\rm rem}\cup\{b\}\cup\{d\in U_{\rm rem}:cd\in K_u\}.
$$
This is independent since $b$ misses $Z$ and the last set, and covers $K_u$. Thus $y,b,t,c,z,y$ works in the original domain. Either $ct$ has a witness in $R$ (all other reopened points see $u$), or $c,t$ each have supported edges to $H\cap N(u)$. In both pentagons consecutive non-$y$ vertices require distinct $Q$ contacts by clique exclusion.

Finally put $I=U\cap N(b)\cap N(c)$. If no member sees both classes, distribute $I$ between $Q$ and $H$, choosing for each a class it misses. This is legal since $I$ is independent, marked at $u$ and misses $y$ by tip independence at $uy$. Now $A=Z\cup\{b\}\cup((U\setminus I)\cap N(c))$ is independent and covers all remaining edges. This proves the further common-neighbour assertion without asserting support for the same point.

## 4. Smaller-cap test and four-tip frontier

Here is the replacement for the clean-link hypotheses in [Guard §2](../../JointRepair/Guard.md). At **either** root $r$, let $L$ be its actual link on $D$, $M_L$ its supported edges and $F$ all bare contacts and tips of $rs(r)$ there, including any in $T,H$. Start $X=F$ and iterate
$$
 Y=N_L(X),\qquad X\gets X\cup N_{M_L}(Y)
$$
to stability. Then $X$ must contain an edge.

Indeed otherwise add two nonadjacent sites to $G[D]$, with rows $H$ and $V(L)\setminus Y$. The latter lies in an old neighbourhood, hence creates no four-clique. Any promoted old edge was marked via $r$, so the old selection is ambient-safe. Always restore $y,l,v$, adding $w$ for the first site and $r$ for the second. The first excludes $H$. The second has bare spokes to $X$, excluding $F$. A selected link edge with both ends in its row would give a triangle. With an end in $Y$ it needs a witness in $D$ since neither site can witness it, forcing its other end into $X$. This proves all returns by §1. The result has cap at most $C-3$ and order $n-13=M(C-3)+1$, impossible.

Equivalently an obstruction is an odd walk between forced points with every even-numbered edge supported. Indeed each point of $X$ is reached by an even walk of this form, and joining two by an edge and reversing the second walk gives the claim. Conversely such a walk forces its penultimate vertex into $X$. On an arm with only old neighbours and $T$ apart from isolated bare contacts, the nonisolated link is bipartite between old neighbours and $T$. Delete even closed segments to obtain a simple path. Its forced ends are an old crossing tip and a tip in $Q$ seeing $s(r)$, since $H$ misses that partner. They are nonadjacent, so the path has length 3 or 5 for $|T|=3$ (at most $2|T|-1$ in general). Its first $T$ vertex misses the partner by tip independence. This applies to the clean arm of a double and to every bare arm of a split. For the other arms only the walk conclusion is automatic.

**Frontier at 20.** The unresolved split has either the two forced edges of §2 with at most one shared tip, or a bare spoke into $H$ with the path above. The unresolved double needs one of the two strengthened pentagons and the clean-arm path. In particular having at least two shared tips rules out all nonexceptional placements. The first difficulty with the reassignments is an edge whose ends both meet $Q$ and cannot be put together in one independent guard. The path test need not remove that difficulty.

## 5. Union 19 and fewer tips

Reflect at 19 so the additional nonroot $d$ belongs to $X_i,X_j$. MixedRows §§2–5 leave private exclusives only at $x,l$, at least one at each. Four tips still leave two extra exclusive slots on the ten.

* If $d$ is an exclusive, there is one private exclusive at $x$ and three private tips. By Twenty §3 this private point must be bare at $x$ in $H$. Thus $d\notin C_x$, since two extras at $x$ outside $X_k$ would both be marked by MixedRows §4. Only $d\in C_u$ survives, with the path test on both arms.
* If $d$ is a tip, there are two private exclusives at $x$ and two private tips. Both exclusives miss $l$ and have supported opposite contacts already on their respective single reopenings by MixedRows §§4–5. Section 3 applies reflected without change, since its proof uses only the double placement on $D$ and the mixed union of 16 at that end (the initial Twenty §4 deductions follow also by moving an exclusive already in $H$ out of the side and using §2's single-point cover, or taking $A=F_u$ if both see their partner, in the unreflected notation). Thus $Q=T$ has size two, and contacts alternate along the four nonpartner vertices of the pentagon, since consecutive contact sets are disjoint. The clean-arm path has length three.

For completeness the remaining **lower** tip counts follow by subtracting the compulsory partners. With $h$ total tips there are $6-h$ extra slots, at most two per arm. At 20, three tips require $(2,1)$ up to reflection and two tips require $(2,2)$ in private counts, with $h-1$ private tips. At 19 at most one slot is shared and at most two private, all private exclusives at $x$ on the ten. Thus only three tips remain below four, with $d\in C_u$, two private exclusives at $x$ and two private tips. The same reflected double conclusion as for a shared tip applies because $d$ is outside $D$. At 20 with fewer tips the other arm of a double need no longer be clean. The general walk test still applies. These are necessary residual cases, with no existence claim.

**Verification status for §§1–5.** All new arguments are paper proofs. The only site profile invoked is the existing one in [Twenty §1](../../JointRepair/Twenty.md) and [Guard §1](../../JointRepair/Guard.md). No new computation, tested conjecture or compiled Lean result is used. The base is 6c673c32fa0c636a110600bbd9a2e112e86d5bea on research/rr-joint-repair.

## 6. Two unshared tips and the clean arm

**Continuation theorem (conditional exclusion at both unions).** Orient the double at $u$ and the clean arm at $x$, reflecting §5 at union 19. Take four total tips and $|Q|=2$. At 19 this is the case of the shared row label being a tip, so $T=Q$. At 20 write $T=Q\cup\{j\}$, where $j\in H$. In this section $j$ as a vertex denotes only that shared tip. Put
$$
 Z_x=R\cap T_{xl},\qquad H_u=H\cap N(u).
$$

For **every** $p\in Q\cap N(l)$, writing $Q=\{p,q\}$, there must be an intrinsically safe selection $E$ of size $C-3$ on $D$ with all of the following properties.

1. It contains $p$ and some $h\in H_u\cap R$ adjacent to $p$. It avoids $\{q\}\cup S_u$.
2. It meets $Z_x$ at 19, and meets $Z_x\cup\{j\}$ at 20.
3. Every selected member of $H$ shares a neighbour in $D$ with $p$ and with every selected member of $Z_x$. In particular $ph$ must have a surviving witness. Section 7 strengthens this to witnesses surviving repeated deletions.

The quantifier is nonvacuous by the clean path. Thus the double is excluded, for example, if for even one such $p$ there is no supported edge to $H_u$, or if the link reduction in §7 eliminates all such support. Here $p$ is a marked **tip** of $ux$, unrelated to the bare label in Guard.

### Combining the two links

In either pentagon the four vertices in order away from $y$ each see exactly one of the two tips of $Q$, alternating along the path. Indeed consecutive vertices see disjoint nonempty subsets by clique exclusion at $u$. The first and last therefore see different tips. As both endpoints see $y$, neither tip can see $y$ (the link of $u$ is triangle-free). In particular the clean path ends at a tip missing $y$.

At 19 that path has the form $z,q,d,p$ with $z\in Z_x$, $d\in R\cap N(x)$ and $qd$ supported on $D$. Here $q$ misses $l$ and $p$ sees it. At 20 take a shortest path of §4. It has form $z,t,d,p$ or $z,t,d,t',d',p$ with the intermediate tips in $T$ missing $l$ (otherwise truncate), the intermediate old vertices in $R\cap N(x)$, and even steps supported on $D$. In particular a length-five path uses the shared tip internally. The proof below works for any $p$ seeing $l$, even if another choice already ends a shorter path.

**Partition.** Write $S_u=I\sqcup B$ with $I,B$ independent and $I$ missing $N(q)$. The following choices prove existence, using $U=S_u\setminus\{b,c\}$ as in §3.

* If neither exclusive sees $y$, they are adjacent. Name the one seeing $q$ by $c$. Take $I=S_u\cap N(c)$. This contains $b$, is independent in the triangle-free link, and misses $N(q)$ by the edge $cq$ in that link. The rest is $c$ and old vertices missing $c$.
* If one sees $y$, the two exclusives are nonadjacent and see the same tip by their distance two on the path. If they see $p$, take $I=\{b,c\}$. If they see $q$, take $I=U\cap(N(b)\cup N(c))$. In the latter case $I$ misses $N(q)$ by triangle freedom in the link and the remaining old vertices miss both exclusives.

This partition uses ordinary edges even when unsupported. It allows the clean tip $p$ to leave the common guard altogether.

### Moving the clean tip

Keep the fifteen sites of [Twenty §1](../../JointRepair/Twenty.md), with their five disjoint classes now given by
$$
 A=\{p\}\cup(S_x\setminus N(p)),\quad
 P=S_x\cap N(p),\quad B=S_u\setminus I,\quad H,\quad Q'=\{q\}\cup I .
$$
Here $S_x$ is entirely old and independent, and $Z_x\subseteq A$ by tip independence at $xl$. All five classes are independent. The letter $Q'$ replaces the site's original $Q$ class only. Actual tips and all witnesses are still computed on $D$.

For clarity, the only profile bounds used from Twenty are as follows. A hit means that the old selection meets the indicated class.

| Condition | Maximum allowed sites |
|---|---:|
| $H,Q'$ missed | $6-[A\text{ hit}]-[B\text{ hit}]$ |
| $H$ missed, $Q'$ hit | 4 |
| $H,Q'$ hit | 3 |
| $H$ hit, $Q'$ missed | 4, reduced to 3 if $B$ and at least one of $A,P$ are hit |

We can first replace $G[D]$ by any graph on $D$ whose intrinsic safe selections stay intrinsically safe in $G[D]$, with the five classes still independent and no new marks or four-cliques. Section 7 supplies such edits. All site edges are bare and the old mark $yv$ disappears. Hence some safe selection with old part $E$ and $k$ sites has $|E|+k>C$. Always return $y,l,v$, so $|E|\le C-3$.

* Missing $H$ restores $w$. If $Q'$ is missed too, missing $A$ restores $x$ and missing $B$ restores $u$. At $x$ only old neighbours remain and no $xl$ tip. At $u$ only $p$ can remain as a neighbour, and it misses $y$. If both return, no $ux$ tip remains. Thus this case pays in full.
* Hitting both $H,Q'$ pays with the three permanent roots. When $H$ is hit and $Q'$ missed, missing both $A,P$ restores $x$ because all its remaining neighbours lie in $H$, with marked spokes and no $xl$ tip. This is the backup quartet $y,l,v,x$.
* The only possible excess now has $B,Q'$ missed, $k=4$ and $|E|=C-3$. At $u$ only $p$ and neighbours in $H$ remain. All spokes are marked, and none of these neighbours sees $y$. Failure to return $u$ forces $p,h\in E$ with $h\in H_u$ and $ph$ an edge. A shared tip misses $p$, so $h$ is old.

If $E$ misses both $Z_x$ and any shared tip, discard $p$. Now $x$ has only old neighbours and no $xl$ tip, $u$ has only neighbours in $H$, and $ux$ has no tip left. Adding $u,x,y,l,v$ gives $C+1$, impossible. This proves the first two assertions. In particular at 19 the forced old tip need not be the starting vertex of the clean path. The argument does not identify them.

## 7. Surviving support on the same selection

Fix $p$ as above. Start at $G[D]$ and **protect** the original edges $ph$ for $h\in H_u\cap N(p)$. Use the following operation any number of times, recomputing links in the current graph. It extends the single-link deletion of [Bare §5](../../JointRepair/Bare.md).

At any vertex $s$, take a connected bipartite component with an edge in the current link of $s$. Erase the spokes from $s$ to one shore, provided none of those spokes is protected. Only marked edges are erased. Every triangle destroyed has a retained spoke to the opposite shore, now bare because all its witnesses lay on the erased shore. Thus each new intrinsic safe selection was safe before the operation. This explains why the test protects $ph$ itself. Simply deleting that edge could otherwise make its two endpoints selectable together without support.

Call the resulting graph $D_*$, on the same vertex set $D$. For the final site comparison add every missing $H,A$ edge whose ends have no common neighbour in $D_*$. These additions are bare. A triangle with one new edge contradicts the common-neighbour test, and one with two or more contradicts independence of the two classes. The classes remain independent and every safe selection still projects back. Hence §6 applies. Every selected $H,A$ pair has a common neighbour in $D_*$, since otherwise it is now bare. This proves assertion 3 even after **any** such sequence, with $E$ allowed to depend on the sequence. In particular the protected $ph$ forced on $E$ lies in a triangle $phf$ in $D_*$. Its witness $f$ lies in $R$ and misses $u$ by clique exclusion at $u$ in the original graph, since every reopened point sees $u$. It lies outside $E$.

**Explicit exclusion test.** Continue until no legal deletion remains, which terminates by strict edge decrease. In every such terminal graph a triangle $phf$ as above must survive with the following properties.

* In the links of $h$ and $f$ the components containing respectively $pf$ and $ph$ both contain odd cycles. Indeed at any centre other than $p$ at most one incident spoke is protected, so a bipartite component with an edge would admit a deletion on the other shore.
* In the link of $p$ the component containing $hf$ either contains an odd cycle or contains an odd path from $h$ to another protected neighbour. In the bipartite case both shores must meet the protected set. Such a path has length at least three by independence of $H$.

Consequently it also suffices for exclusion that, in the original link at $p$, every component meeting a protected neighbour is bipartite with all its protected neighbours on one shore. Another sufficient condition is that for every original triangle $phf$ at a protected edge, at least one of the indicated components at $h,f$ is bipartite. Deletions cannot create odd cycles. These tests concern actual link graphs on $D$, without an assumption of bipartiteness.

**Remaining obstruction.** At 19 one still has to exclude a surviving supported $ph$ on a maximum selection with an old $xl$ tip and the simultaneous common neighbours just proved. At 20 the same obstruction can instead use the shared tip, and if both members of $Q$ see $l$ the test applies separately to each. The clean path alone does not locate the witnesses outside these residual components. Neither union is excluded unconditionally here.

Sections 6–7 are paper arguments using only the previously verified site profile. There is no new Lean theorem or computational exclusion.

### Independent profile replay

Run from the repository root with Python 3.10 or later and assertions enabled.

~~~text
python RamseyRelative/Parallel/121-fewtips/profile.py
366 independent lists, 32 hit patterns, 30 tight
~~~

The script checks the triangle-free site graph and independent groups, enumerates all site subsets, then maximizes compatible size separately for each hit pattern. It checks only the site inequalities, with no host enumeration.

## 8. Union 19 first: old witnesses and an exchange at the same maximum

Keep the orientation of §6. This section strengthens the conditional exclusion, without assuming that bipartite link deletion finishes the job. Write
$$
 H_0=H\cap R,\qquad Z=Z_x,\qquad
 A_0=(N(u)\cap R)\setminus H_0,\qquad
 W=R\setminus(H_0\cup Z\cup A_0).
$$
At 19 we have $H=H_0$ because $T=Q$ and neither exclusive is in $H$. Fix the clean-path endpoint $p$. The following test uses only $R$ and this one reopened point. In particular it eliminates **all** cases in which the simultaneous witnesses between selected opposite and clean crossing tips require $q,b,c$.

**Theorem.** At 19 choose any independent $P_0\subseteq W$ anticomplete to $A_0$, including the empty set. Work on $D_1=R\cup\{p\}$. Protect every edge from $p$ to $H_0\cap N(u)$ and perform any sequence of §7 link deletions on $D_1$. Call the result $D_1^*$. There is a selection
$$
 E=\{p\}\sqcup H'\sqcup Z'\sqcup T_0,\qquad |E|=C-3
$$
intrinsically safe on $G[D_1]$ and $G[D]$, with nonempty $H'\subseteq H_0$, nonempty $Z'\subseteq Z$, and $T_0\subseteq W\setminus P_0$. Some $h\in H'$ sees both $p,u$. Every pair in $H'\times(\{p\}\cup Z')$ has a common neighbour in $D_1^*$ **in $R$**. For every such $h$ the exchange inequalities below must hold on this very selection.

**Proof of the selection.** On reopening only $p$, the exterior has loss 18. The only $ux$ tip is $p$, the $xl$ tips are $Z\cup\{p\}$, the $vw$ tips are $H_0$, and the $uy$ tips are old and contained in $A_0$. In particular $p$ misses $y$ by §6. Old root neighbourhoods are independent with marked spokes. No additional chord acquires a tip on this smaller domain.

Complete missing pairs between $H_0$ and $Z\cup\{p\}$ with no common neighbour in $D_1^*$ as in §7. Use the eighteen sites of [Surrogates §2](../../JointRepair/Surrogates.md) with rows
$$
 A_0\cup P_0,\qquad Z\cup\{p\},\qquad H_0 .
$$
These are disjoint independent sets, using tip independence at $xl$ for the middle one. If $m$ rows are missed the site count is at most $3+m$. The graph has the original order, no four-clique and fewer marks. Some selection therefore exceeds the cap. Its exterior part is intrinsically safe before the edits. It stays intrinsically safe on enlarging the domain to $D$, since adding possible witnesses cannot make an old marked edge bare.

Always return $y,l,v$. Missing the third row restores $w$, missing the second restores $x$, and missing the first restores $u$ unless both other rows are hit. Indeed the only possible contacts at $u$ after missing the first are $p$ and old members of $H_0$, none seeing $y$. If both $u,x$ return, $p$ is absent. Consequently the only excess has exactly the first row missed and four sites. The exterior part has size $C-3$. Failure to restore $u$ gives $p,h$ as claimed. Without an old $xl$ tip we could discard $p$ and add $u,x,y,l,v$, impossible. Finally the completion enforces all the common neighbours. None can be $p$ even for an $H',Z'$ pair, because $p$ misses $Z$. This proves the assertion. In particular an edge erased at an earlier step cannot serve as a witness spoke in $D_1^*$.

### A simultaneous exchange, including nonadjacent pairs

Fix one of the forced $h$. With neighbourhoods in $D_1^*$ put
$$
 F=N_*(h)\cap N_*(p),\qquad
 G_z=N_*(h)\cap N_*(z)\quad(z\in Z'),\qquad
 L=F\cup\bigcup_{z\in Z'}G_z .
$$
Each set in this union is nonempty. Count distinct vertices only. All lie in $W$. Indeed they are old, and seeing $h$ prevents them from seeing $u$ by the old return, or $v,w$ by the paid returns. Seeing $p$ or $z$ prevents them from seeing $l$ by the paid return. In particular $F$ misses $E$ by the triangle $phf$ for each $f\in F$. A member of $G_z$ can already be in $E$ if $hz$ is absent. We make no assumption that $F,G_z$ are disjoint or that a witness of $hz$ differs from a witness of $ph$.

The key fact is that **the entire union $L$ is ambient-safe**, as a subset of $N_G(h)$. Each internal edge has ambient witness $h$ and an internal triangle would complete a four-clique. There is no need to choose just one witness or to assume independence of the union. One may enlarge $L$ all the way to $W\cap N_G(h)$.

Here is an explicit obstruction to survival. Let $s=|H'|$, $t=|Z'|$. For each $Y\subseteq L\setminus T_0$, let $\tau(Y)$ be the minimum number of points deleted from $T_0$ to make the remainder safe together with $Y$ using **ambient** marks. This is a cover number on $T_0$. Its constraints are as follows.

* force every point making a bare edge with $Y$ or a triangle with two members of $Y$,
* cover every edge of $G[T_0]$ whose ends have a common neighbour in $Y$.

The two sets separately are safe, so this lists every mixed conflict. Then necessarily
$$
 \boxed{\quad |Y|\le s+t-2+\tau(Y).\quad} \tag{8}
$$
Indeed every ambient-safe subset of $W$ accepts all six roots. The original rows return on $R$, and all active tips are excluded by the definition of $W$. Thus $\rho(W)\le C-6$. We have $|T_0|=C-4-s-t$. After the minimum deletion, adjoining $Y$ and the six roots gives (8). In particular the exchange discards **both** the selected opposite and clean crossing tips and credits one root for each cleared crossing. An argument discarding $p$ alone does not get these two credits.

A sharper version can keep part of either crossing. For $U\subseteq H'\cup Z'$ take $\tau_U(Y)$ by the same instructions on $(E\setminus\{p\})\setminus U$. Then
$$
 |Y|+[H'\subseteq U]+[Z'\subseteq U]\le |U|+\tau_U(Y). \tag{9}
$$
The old part now admits $u,y,l,v$, also $w$ if $H'$ was removed and $x$ if $Z'$ was removed. The witnesses introduce no new crossing tip. This proves (9) even if the cover clears a further crossing whose credit was not counted.

**Exclusions.** With just one selected tip of each kind, every $f\in F$ needs a bare conflict or a triangle on $T_0$ itself. The discarded triangle $phf$ and even conflicts using the old $z$ no longer help. If $hz$ is an edge, $G_z$ also misses $E$. Two distinct witnesses in $F\cup G_z$ cannot have all their mixed conflicts with $T_0$ covered by one label, including conflicts using both witnesses. In general any choice of $U,Y$ violating (9) excludes the proposed selection.

### A sufficient exclusion test without constructing a maximum

The following weaker test needs no knowledge of $T_0$. Choose $P_0$ and the deletions first. Range over nonempty $H',Z'$ with the common-neighbour requirements above and with $\{p\}\cup H'\cup Z'$ intrinsically safe on $G[D_1]$. Require also at least one protected $ph$ with $h\in H'$. For each such $h$ form $L$ as above and put
$$
 Y=F\cup (L\cap P_0)\cup\bigcup_{z\in Z':\,hz\in E(G)}G_z .
$$
All these vertices are outside $E$ for any realizing selection. In $W\setminus(P_0\cup Y)$ force and cover the same mixed conflicts with $Y$ as for (8), calling the minimum $\kappa$. No safety of this larger domain is assumed. Restricting its cover to $T_0$ shows $\tau(Y)\le\kappa$. Thus if **every** candidate pair of sets admits even one such $h$ with
$$
 |Y|>|H'|+|Z'|-2+\kappa ,
$$
the one-end placement is impossible. This is a sufficient incidence test, with no search over graphs of a fixed order. For example, when all candidates have $s=t=1$ and $hz$ is an edge, a single cover point for the mixed conflicts on the larger domain suffices for exclusion whenever the two witness sets together have at least two distinct members.

### A second test at 19 with an unrestricted independent guard

One can drop the anticompleteness condition on $P_0$ by giving up the guarantee that every $G_z$ is nonempty. This version is useful for ruling out simple conflicts at a $ph$ witness. Use the **full** $D$ at 19, the partition $I,B$ of §6, and the fifteen sites with the following classes in the order of the profile.
$
 A_{\rm site}=B,\quad B_{\rm site}=\{p\}\cup Z,\quad
 H_{\rm site}=H,\quad Q_{\rm site}=\{q\}\cup I,\quad P_{\rm site}=P_0 .
$
Here $P_0$ is any independent subset of $W$. The classes are disjoint since $S_u$ consists of $A_0$ and the two exclusives. Repeat the deletions of §7 and its completion between $H$ and $\{p\}\cup Z$. The permanent three roots and the cases missing $H$ work as in §6 with the two arms interchanged in the profile. More explicitly, off $Q_{\rm site}$, missing $B_{\rm site}$ restores $x$ **even when $H$ is hit**, since $T=Q$ and all remaining neighbours at $x$ are old with no $xl$ tip. Missing $A_{\rm site}$ restores $u$ when $H$ is missed. Both returns together exclude every $ux$ tip. Hence the only excess requires $H,B_{\rm site}$ hit, $Q_{\rm site},A_{\rm site},P_0$ missed and four sites. The same argument gives the $C-3$ selection with $p,h$ and an old $z$, now avoiding this arbitrary $P_0$. Use only old members of $G_z$ for the exchange. The selections in the two tests need not coincide.

**A link obstruction for a unique opposite contact.** Suppose there is only one possible protected endpoint $h$ after the chosen deletions on $D$ (only one protected edge still supported), and every possible selection above has $s=t=1$, for instance by the completion tests alone. Then for **each** surviving $ph$ witness $f$, the graph on $N_G(f)\cap W$ contains an odd cycle. Otherwise take $P_0$ to be one shore in each bipartite component together with all isolated vertices of that graph. It is independent and contains every bare neighbour of $f$ in $W$, since those are isolated there. The remaining neighbours are independent. Thus adjoining $f$ to $T_0$ costs zero deletions, violating (8). More generally it suffices for exclusion to have one independent $P_0$ simultaneously covering the bare neighbours and link edges in $W$ for one surviving witness per possible $h$, under the same singleton condition. This test removes the two selected crossing classes from the link before testing for odd cycles. Odd cycles through $h$ in §7 alone do not satisfy it.

## 9. What transfers to 20

At 20 reopening $p$ alone leaves loss 19, so the eighteen-site argument of §8 does not pay. Use instead the §6 selection after §7 on the full $D$. Write $H'=E\cap H_0$, $Z'=E\cap Z$, $\epsilon=[j\in E]$, and $T_0=E\setminus(\{p,j\}\cup H'\cup Z')$. We still have $h\in H'$ and $|Z'|+\epsilon\ge1$. Keep every surviving witness of $ph$ (all are old), but intersect each $G_z$ with $R$ and allow it to be empty. A common neighbour on $D$ need not survive this restriction.

Now $T_0\subseteq W$ has size $C-4-s-t-\epsilon$. The proof of (8) gives
$$
 |Y|\le s+t+\epsilon-2+\tau(Y).
$$
For (9) discard $j$ if present before taking the cover, adding $\epsilon$ to the right side. If $Z'$ is empty the $x$ credit applies automatically after this deletion. Thus even when the only substitute for an old clean tip is the shared tip and $s=1$, every $ph$ witness needs a conflict on $T_0$ itself. No old $hz$ witness is then promised.

**First remaining obstruction.** These arguments do not yet exclude every surviving triangle. At 19 there could still be a simultaneous old witness family whose conflicts on the rest of the maximum selection cost enough to satisfy (8) and (9), including the possibility of the same witness serving several pairs. At 20 the shared-tip alternative and loss of old witnesses add the exceptions above. No unconditional exclusion or existence claim is made.

### Verification for the continuation

The deductions in §§8–9 are paper proofs. No new Lean result or conjectural exclusion is used. The additional check in [profile.py](profile.py) constructs the eighteen sites from the three rows of masks in Surrogates, checks triangle freedom and group independence, and enumerates all $2^{18}$ subsets. The second line gives the maximum independent size with the allowed groups in binary order, body always allowed. The first line replays the earlier fifteen-site calculation.

~~~text
python RamseyRelative/Parallel/121-fewtips/profile.py
366 independent lists, 32 hit patterns, 30 tight
18 sites, maxima by allowed groups: 3 4 4 5 4 5 5 6
~~~
