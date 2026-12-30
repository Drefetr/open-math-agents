# A twenty-vertex repair with a split contact set

Take three disjoint edges of ambient losses $(10,9,9)$ in one neighbourhood of a minimum-marked first failure. Use [MixedRows](MixedRows.md) for the reduction to
$$
 x,u,y,v,w,l,x,\qquad e_i=ux,\quad e_j=yv,\quad e_k=wl
$$
in cyclic order, with $ux$ the ten. The graph is finite, simple and $K_4$-free. A safe set contains no bare pair and no triangle. The cap is $C$, and the failure has order $n=M(C)+1$.

**Result.** If the ten has five tips, all its extra cost outside the tips and the two forced crossing partners is a single exclusive label $p$. In a surviving first failure this label must be **bare at its root and a tip of the opposite crossing**. In particular, when both ends of the ten have only marked incident edges, it has at most four tips. The result allows shared triangle witnesses and supported link edges. The formal theorem below works on the same exterior for either choice of which roots to restore.

The three prices give no automatic lower bound of five on the tip count. [Bare](Bare.md) treats the exceptional bare contact, and §5 gives examples where the choice of an additional contact matters. The general comparison remains open.

## 1. Two assignments of guards

Write $T_{ab}=N(a)\cap N(b)$. Fix the minimum rows $X_i,X_j,X_k$. Let $D$ be the exterior of $X_j\cup X_k$ and $R=D\setminus X_i$. Thus $|D|=n-15$ and $|D|-|R|$ is five or four. All six roots lie outside $D$. Each of the base pairs $yv,wl$ can be inserted into any ambient-safe selection in $D$ individually. A triangle with two base roots and a point of $D$ can only use $vw$.

Take five disjoint independent classes $A,B,H,Q,P$ in $D$. For each row of this table a root is available if the exterior selection misses every class named in its column. The roots $y,l,v$ are always available.

| Assignment | $w$ | $u$ | $x$ |
|---|---|---|---|
| First | $H$ | $A,Q,H$ | $B,Q$ |
| Second | $H$ | $A,Q,P$ | $B,Q,H$ |

For **each** assignment impose [Reopening §1](Reopening.md) on the six safe roots. Every exterior bare neighbour of a root belongs to its guard. Each link edge at that root with a witness in $D$ meets its guard. Each tip in $D$ of a root edge lies in the union of its two guards. A guard is the union of all classes in its column. Only the individual classes need to be independent.

**Transfer theorem.** These tests give a graph on $|D|+15$ vertices with the same safe-set bound, no four-clique and strictly fewer marked edges. In particular when $|D|=|R|+5$ this recovers all twenty labels.

Keep the whole induced graph on $D$. Add fifteen sites numbered from zero with the following full symmetric adjacency masks, bit $i$ standing for site $i$.

~~~text
10770 17697 6472 26244 16833 706 9268 6200 8214 4137 4170 16517 1668 329 2074
~~~

Join each class to exactly its own group of sites.

| Class | $A$ | $B$ | $H$ | $Q$ | $P$ |
|---|---|---|---|---|---|
| Sites | 6, 7 | 2, 4, 5 | 8–11 | 12–14 | 0, 3 |

Site 1 has no exterior contacts. The graph on the sites is triangle-free, each group is independent and no triangle uses a site in the output. Thus every new edge is bare and the only remaining marks have witnesses in $D$. The mark $yv$ has disappeared.

The old part $E$ of every safe selection is intrinsically safe in $D$. Its site part is independent and avoids the groups of all classes hit by $E$. The maximum number of compatible sites satisfies the following bounds, verified in [SplitSites.lean](SplitSites.lean) and independently in [bare.py](bare.py).

| Hit classes | Bound |
|---|---:|
| $H,Q$ both missed | $6-[A\text{ hit}]-[B\text{ hit}]$ |
| $Q$ hit, $H$ missed | 4 |
| $H,Q$ both hit | 3 |
| $H$ hit, $Q$ missed, $B$ and at least one of $A,P$ hit | 3 |
| All other cases with $H$ hit | 4 |

When $H$ is missed, use the first assignment. It permits all four base roots and, with $Q$ missed, each extra root whose individual class is missed. When $H$ is hit, the three permanent roots always return. For four with $Q$ missed, take $x$ under the first assignment if $B$ is missed. Otherwise $A,P$ must both be missed and $u$ returns under the second assignment. The original cap now pays for the selection. This proves the transfer theorem.

## 2. Constructing the guards from the actual links

Use $H=D\cap T_{vw}$ and $Q=(D\cap T_{ux})\setminus H$. In particular any shared tip is assigned to $H$ only. Put
$$
 S_r=(D\cap N(r))\setminus(H\cup Q),\qquad r\in\{u,x\}.
$$
These sets are disjoint. Write $s(u)=y,s(x)=l$. A chord incident with $u$ or $x$ has no tip in $D$ by [MixedRows §2](MixedRows.md). For instance a tip of $uw$ would form with $u$ an ambient-safe pair outside $X_k$ blocking $w$. No tip of $vw$ sees $y$ or $l$.

For each $r$ use the following subsets of $S_r$.

* Let $F_r$ consist of bare neighbours of $r$ and tips of $r s(r)$ in $S_r$.
* Let $J_r$ consist of points adjacent to a neighbour of $r$ in $H$ by an edge with a witness in $D$.
* Use as link edges on $S_r$ only edges having witnesses in $D$.

Assume all spokes from $u,x$ to $H$ are marked whenever present. It suffices to find independent $A\subseteq S_u$ and $B\subseteq S_x$ covering the respective link edges, with
$$
 F_u\subseteq A,\qquad F_x\cup J_x\subseteq B,\qquad
 P=J_u\setminus A\text{ independent}.
$$
Indeed the first assignment guards every link edge from $H$ at $u$ by $H$ itself, and the second guards it by $A\cup P$. At $x$ both assignments suffice by $B$. All link edges touching $Q$ are covered and $H$ itself is independent. Of the extra two-root conflicts, $ux$ is guarded by $Q$ and whichever of $u,x$ has the $H$ guard. The other two active crossings are covered by the forced sets or $Q$. Both base pairs have clean individual links by their ambient returns. This proves every test of §1. The same criterion works with the roles reversed, by reflecting the cycle.

**An exact search for this criterion.** For a single arm with required set $F$, assign a bit $b_z$ to each vertex of $S_r$ for membership of the cover. On every edge of $G[S_r]$ forbid $11$, on every supported edge forbid $00$, and force every point of $F$ to one. For the split arm additionally forbid $00$ on all edges within $J_u$. On the other arm force $J_x$ to one. These are binary clauses. They are necessary and sufficient for this particular choice of guards. In particular, support is tested in the enlarged exterior, even when an edge has its only surviving witness among the reopened labels.

## 3. One private exclusive

Suppose the private part of $X_i$ consists of tips of $ux$ and just one exclusive label $p$ at $u$, so $up$ is an edge and $xp$ is absent. On $R$ each root neighbourhood is independent and every spoke is marked. Thus $S_x$ is independent, $S_u\setminus\{p\}$ is independent, and the only possible bare spoke into $H$ is $up$ itself. Except when $up$ is bare and $p\in H$, take $B=S_x$ and proceed as follows.

1. If $p\in H$, use $A=S_u$. The spoke $up$ is marked in this case.
2. If $p\notin H$ and $up$ is bare, again use $A=S_u$. The bare contact has no neighbour in the link of $u$.
3. If $p\notin H$ and $p$ sees $y$, take $A=F_u$. These are tips of $uy$, including $p$, and every link edge on $S_u$ meets $p$. The remaining points of $J_u$ lie in the old independent neighbourhood.
4. Otherwise take $A=S_u\setminus\{p\}$. No forced contact is lost, every link edge meets $A$, and $P$ is empty or the singleton $p$. This pays even if $p$ sees both an old tip of $uy$ and a tip of $vw$ through edges supported in the same exterior.

In each case §2 applies. With five tips on the ten the row formula gives $c_u+c_x=3$, and the two compulsory partners already use two places. The remaining exclusive must be private by [MixedRows §2](MixedRows.md). This proves the result stated above. With six tips neither extra contact exists, and [Private](Private.md) already applies. At union size 19 the same proof works for a single private exclusive, regardless of the status of the extra shared label.

[Twenty.lean](Twenty.lean) proves `Erdos151.Mixed.recover_twenty` from the two explicit `Covers` tests, independent disjoint contact classes, the original cap, clique exclusion, the distinct roots outside $D$, the edge $yv$ and the size difference five. The finite output is specified by its domain and enumeration. The cap counts distinct old and new labels separately and the mark inequality counts both orientations. The derivation from ambient prices, the binary criterion and the minimality contradiction are paper deductions.

## 4. Four tips force additional incidence on the enlarged exterior

Suppose the ten has four tips and the union has size twenty. There are exactly two private exclusives on that pair. The following tests refine [MixedRows §§4–5](MixedRows.md). All supports in this section use **the same** $D$, which contains every private label of the ten and no private label of either nine.

For $r=u,x$ mark an edge of $G[S_r]$ for the purposes of this test if it is supported in $D$ or if both ends belong to $J_r$. Write $K_r$ for this edge set. Then a split guard at $r$ requires precisely an independent set containing $F_r$ and meeting $K_r$. Independence always uses the full graph on $S_r$. This is the binary criterion of §2.

**Both labels at one root.** Say they are $b,c$ at $u$. Neither spoke is bare by [MixedRows §4](MixedRows.md), and $x$ has an independent side. Neither label can lie in $H$. Otherwise there is at most one extra point in $S_u$, and the choices of §3 still work. Indeed every link edge between $H$ and $S_u$ is accounted for by $J_u$, even if one end is an extra point in $H$. Put $U=S_u\setminus\{b,c\}$ and $Z=U\cap N(y)$. The set $U$ is independent. Both $b,c$ cannot see $y$, since then $F_u$ covers all link edges and $J_u\setminus F_u$ is independent.

* If neither sees $y$, the edge $bc$ must belong to $K_u$, since otherwise $A=U$ works. Moreover both $b,c$ must see $Z$. If $b$ misses $Z$, take $A=Z\cup\{b\}\cup(U\cap N(c))$. No point of $U$ sees both ends of $bc$ by clique freedom. This gives a valid split guard, a contradiction. Thus there is a pentagon $y,z_1,b,c,z_2,y$ in the link of $u$ with $z_1,z_2\in Z$. Even when $bc$ loses its witness in $D$, **both** $b,c$ must then have supported contacts to $H\cap N(u)$.
* If just $b$ sees $y$, one must have a point $t\in U\cap N(b)$ with $ct\in K_u$. Otherwise take $A=Z\cup\{b\}\cup\{z\in U:cz\in K_u\}$. Since $b$ cannot see $Z$, this set is independent and covers $K_u$. The point $t$ forces $bc$ absent by clique freedom. Now $c$ sees some $z\in Z$, or $A=Z\cup\{b,c\}$ works. Thus the pentagon $y,b,t,c,z,y$ is forced, with $ct$ supported or both $c,t$ meeting $H$ by supported edges.

In particular the pentagons in this argument use no private point of either nine. This restriction matters when one of those private points was the witness or the contact in a two-pair test.

**One label at each root.** Suppose neither label is bare at its root while witnessing $vw$. At either root $r$ the split test is always available by §3. For the other root to fail the unsplit test, $F_r\cup J_r$ must contain an edge. Indeed, outside at most the one new point $b_r$ the set $S_r$ is independent. If the forced set is independent and omits $b_r$, use the old part. If it includes $b_r$, the forced set itself covers every edge. The same reasoning works when $b_r$ lies outside $S_r$, by taking $S_r$.

Consequently at **both** roots the private point lies in $S_r$ and sees another point of $F_r\cup J_r$, with both ends in that union. At least one end belongs to $J_r$, since $F_r$ is independent. If $H$ shares no tip with $ux$, each old $J_r$ contact is impossible by independence of the old neighbourhood. In that case $b_r$ itself has a supported contact to $H\cap N(r)$ and an ordinary contact to $Z_{r s(r)}=R\cap T_{r s(r)}$, at each root. A bare $b_r$ outside $H$ is excluded by isolation in its link.

These are necessary conditions. The binary tests impose no claim that their failures obstruct arbitrary repairs.

## 5. Why the secondary guard matters

Here is an infinite family where the two tests in [Bare](Bare.md), including both orders of its second test, really can increase the cap if the spare guard is unused. A single additional exterior contact class of size one restores the cap. These are local examples without any first-failure assumption.

For $t\ge3$ take the chordless six-cycle with a hub, four private tips on $yv$ and four on $wl$. Write $T$ for the hub and these eight private tips. Add an independent set $F$ of nine points joined completely to $T$. Add a point $p$ and four independent sets with the following root neighbourhoods.

| Set | Size | Root neighbours of every member |
|---|---:|---|
| $\{p\}$ | 1 | $u,v,w$ |
| $A$ | $t$ | $u,y$ |
| $B$ | $t$ | $x,l$ |
| $H_0$ | 4 | $v,w$ |
| $Q$ | 4 | $u,x,y,l$ |

Join $A$ completely to $B$ and $H_0$, and $H_0$ completely to $Q$. There are no other edges. All these added joins are bare because the ends have disjoint neighbourhoods. Every nonroot link on the roots is triangle-free, and there is no four-clique. The edge $up$ is bare. The exclusive covers use precisely $y,p$ at $u$, $l$ at $x$, and the single crossing partner at each other root. Each required marked partner covers a nonempty star in its exclusive link. All original pairs have five tips. The three losses are exactly $10,9,9$ and the union size is 20.

The two-row exterior $D$ consists of $F,p,A,B,H_0,Q$. It is triangle-free of independence number $t+14$. Its maxima are $F\cup\{p\}$ together with one of $H_0\cup B$, $Q\cup B$, $Q\cup A$. In the original graph a selection using any of $T$ misses all of $F$, and can replace the selected part of $T$ by $F$. It suffices to consider $D$ and the roots. Each exterior maximum forbids $u$ and taking either of the two pairs $vw,xl$ in full. Three roots are attainable. At exterior deficit one at least one of $H_0,Q$ and one of $A,B$ are met. With $H_0$ present the selection hits $B$, so two disjoint crossings are blocked. With $Q$ present the two crossings $uy,xl$ are blocked. At deficit two at least one crossing remains blocked. Thus the original cap is exactly $C=t+17$.

In the first construction of [Bare §2](Bare.md) set $H=H_0\cup\{p\}$ and leave the secondary class empty. The first exterior maximum allows four sites. In the second construction the other two maxima give four sites in the respective orders. The tables give an upper bound of four sites at deficit one and at most five at deficit two, since a selection at either deficit still hits one of $H_0,Q$ and one of $A,B$. Thus the three outputs have cap exactly $C+1$. In the first construction set the secondary guard to any singleton of $F$. Every maximum now permits only three sites and the deficit bounds still apply. The output has cap exactly $C$. This change adds the two bare edges from a single exterior label to sites 0 and 3.

[Mixed host checks](mixed.py) computes the actual input and all four output caps at $t=3,4,7$. A separate 34-vertex host has a marked extra contact with both types of supported link edge in §3 case 4 and a shared tip. It realizes all 32 hit masks. The check enumerates every intrinsic exterior selection on this host and checks the cap payment directly.

**Protecting the common neighbours.** The same examples can be made to pass the simultaneous support test of [Bare §5](Bare.md) on the first exterior maximum, before using the auxiliary guard. Choose $f\in F$, erase its edge to the hub $a$ and insert a vertex $z$ with neighbours precisely $a,f,p$ and all of $B,H_0$. This is an independent neighbourhood. All new spokes are bare and the three pair rows are unchanged. In $D$ the point $z$ now witnesses every $H,B$ pair, including all $p,B$ pairs. The edge $pz$ is bare, so this witness cannot be removed by the bipartite link operation there.

The cap calculations remain exact. Among $T,F,z$ at most nine vertices can be selected. Without $z$ this follows from the complete join minus one edge. With $z$, neither $a$ nor $f$ is available, leaving a complete join of two sets of eight. In either case replacing the selection on these labels by $F$ preserves safety in the input. In the output a selection containing $z$ misses $p,H_0,B,f$. Its exterior size is at most $t+13$ and at that size it meets $A,Q$, allowing at most four sites in each output. At deficit two from $t+14$ it still meets both classes. The old maxima remain, so all four output caps are unchanged. Thus the examples separate common-neighbour completion from the extra guard even on actual caps. They do not demonstrate a failure of all contact choices or of Ramsey comparison.
