# 121 · Four tips on the ten

**Paper theorem.** In the minimum-marked first failure below, at union 20 with four tips, put $H=D\cap T_{vw}$ and $Q=(D\cap T_{ux})\setminus H$. The following incidences are necessary on the **same** $D$.

* For one private exclusive at each end, unless some exclusive is bare at its root and lies in $H$, **each arm** has an edge inside $F_r\cup J_r$ with **both endpoints adjacent to $Q$**. In particular $|Q|\ge2$. The two contacts with $Q$ on an arm are distinct.
* For both at $u$, the pentagon of [Twenty §4](../../JointRepair/Twenty.md) can be chosen with **all four non-$y$ vertices adjacent to $Q$**. Every exclusive missing $y$ also sees $H$. In the pentagon through a common neighbour of the exclusives there must even be a common neighbour seeing both $Q$ and $H$ (possibly different from the one satisfying the support test). Again $|Q|\ge2$.
* In either placement, every arm with no private exclusive except possibly an isolated bare contact in its link has the alternating path obstruction in §4 below. This includes the bare exception on its bare arm.

Here seeing a set means having a neighbour in it. The first two claims strengthen the forced contacts of Twenty. Ordinary adjacency to a guard class need not have support. No placement at 20 is claimed impossible in full. Sections 6–7 below give a stronger exclusion test at both unions when the double has exactly two unshared tips.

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
