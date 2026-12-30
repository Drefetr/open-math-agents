# Two sites across the two supported paths

The [independent return results](FreeReturns.md) resolve all one-edge examples using private tips. With only the cycle and hub available for returns, the sharp cost is one fresh exterior point when $J$ is empty and zero otherwise in these examples. Neither singleton has compulsory roots.

See [the supplement](Supplement.md) for a split of the crossing tips that allows edges between $H$ and $B$ and handles shared tips $J$. It also gives a one-edge obstruction for adaptive returns with $vw$ compulsory on the first singleton.

**Paper result.** Every linked host of [GuardFamily §4](../../JointRepair/GuardFamily.md), for all $t\ge21$, admits two nonadjacent sites on the unchanged $G[D]$ at cap $C-3$. Two constructions work. The first restores outside labels only, with no discards. The second keeps the first row exactly $H$ and uses exchanges in $D$. Neither uses the fifteen-site repair. With first row $H$, even adaptive restoration from the cycle and hub alone has a joint obstruction for nonadjacent sites without exchanges.

Use [Bare §§1–3](../../JointRepair/Bare.md) with cycle $x,u,y,v,w,l$ and hub $a$. Thus $D$ omits the two paid rows of union size 15, $T=D\cap T_{ux}$ has size four, $H=D\cap T_{vw}$ contains the bare neighbour $p$ of $u$, $J=T\cap H$, $Q=T-J$, $H_0=H-(J\cup\{p\})$, and $R=D-(T\cup\{p\})$. Use the minimal Bare choices $A=R\cap T_{uy}, B=R\cap T_{xl}$ when $J$ is empty. Put $P=\{y,l,v\}$ and $F=P\cup\{w\}$. A safe set contains neither a triangle nor an edge with no common neighbour in the stated graph.

At a least failing cap with $C\ge3$, $n=M(C)+1$, the output has order $n-13=M(C)-12$. If $\Delta_3(C)\ge13$, this exceeds $M(C-3)$, impossible by smaller-cap induction. This uses only its order bound, with $M(r)=R(3,r+1)-1$ and $M(0)=0$. No marked-edge descent or numerical gap estimate is assumed. The linked hosts are local models, not asserted first failures.

## 1. A simultaneous test

Fix both rows $U,V\subseteq D$ and a bit for the site edge $st$ before testing anything. Require triangle-free induced rows and, if joined, independent intersection. These are exactly the extra four-clique tests. In the output graph $K$:

* An old edge is marked iff supported in $D$ or contained in a row.
* A spoke is marked iff its endpoint has a neighbour in that row or the sites are joined and the endpoint is shared.
* A present site edge is marked iff the intersection is nonempty.

For each line test all exterior sets $E$ avoiding old triangles and old edges bare in $K$. For each selected site exclude endpoints of its bare spokes and pairs inducing edges inside its row. With both selected and joined require a marked site edge and exclude all shared contacts. This list is exact by enumerating the forbidden pairs and triples. In particular a bare join deletes the last line, while a marked join can relax both singleton tests on spokes and creates new triangles. Nonadjacent sites may overlap freely.

| Sites | Outside labels needed | Initial menu when $U=H$ (site $s$) |
|---|---:|---|
| none | 3 | $P$ |
| $s$ | 4 | $F$ |
| $t$ | 4 | $P+u$ or $P+x$ |
| $s,t$ | 5 | $F+u$ or $F+x$ |

For any menu take all indicated sets safe in **ambient $G$**, with plus denoting union. The unrestricted menu uses every safe subset of $G-D$ of the required size. For each candidate $W$ list the inclusion-minimal $Z\subseteq D$ of size at most two for which $W\cup Z$ is unsafe in $G$, including bare old edges if needed. A line fails exactly when one can choose one listed blocker per candidate with viable union on that line. Indeed every failed candidate has such a blocker by the sizes of forbidden sets, and viability is hereditary for fixed sites. An empty blocker list guarantees success. Thus for two arm choices just cross the lists and test unions of size at most four. This also works with rerouted or joined sites using the actual viability tests above. For a join the initial menu is only a proposed test since $s$ might no longer exclude $H$.

This is an equivalence for the given no-discard menu, extending the local checks of [Reopening §1](../../JointRepair/Reopening.md) and [111 §3](../111-synthesis/Returns.md). Success gives $|E|+|I|+3\le C$ for every selected site set $I$. With exchanges one must instead exhibit a safe set in $G$ of at least that size, counting only fresh additions and subtracting all losses.

## 2. Why choosing either arm can still fail

In the linked family fix nonadjacent sites with $U=H$ and **arbitrary** second row. Require five labels from the cycle and hub on the both-selected line, retaining all of $E$. The hub allows at most three cycle labels, so five must come from the cycle.

1. The singleton $q_1$ forbids both $uy$ and $xl$ in full. Hence it must have a bare second spoke.
2. Any $a_1\in A_1,b_1\in B_1$ together likewise forbid those two disjoint edges. They are nonadjacent and outside $H$, so at least one must have a bare second spoke.
3. Consequently $q_0$ is omitted from the second row by step 2, and $s_u,s_x$ are omitted by step 1. But $\{q_0,s_u,s_x\}$ is now viable with both sites. Its two edges have witness $z$ inside $D$ and its leaves miss one another. It blocks both $u$ and $x$ individually by triangles.

This proves the exclusion without enumerating rows. It goes beyond the separate [fixed-root closures](../../JointRepair/Guard.md) but does not exclude private labels, exchanges, joins or changing the first row.

## 3. Rerouting with no losses

Here is a sufficient structural condition. Take $J=\varnothing$ under Bare's return assumptions and suppose there is a set $L\subseteq D$ such that

* $H\cup B$ and $Q\cup\{p\}\cup L$ are each independent,
* every intrinsically safe selection on $D$ missing the latter row accepts $\{a,u,v,l\}$ in $G$.

The second condition has a local check. Verify the quartet itself, then each singleton and each intrinsically safe pair outside the row with the quartet. This suffices by the blocker argument, using support in all of $D$.

Install exactly those two rows in order, without a join. All spokes are bare and old marks are intrinsic to $D$. The first two lines return $P,F$ by Bare. On the second-site-only line return the quartet. With both sites return $F+x$: the selection lies in $R$, misses $H,B$, and hence admits $F$, the individual $x$ and no active crossing with $x$. In particular the fourth label on the singleton line need not belong to the five on the double line.

For the linked family take $L=\{c_a\}$, the first singleton of the small block. Here $H=H_0\cup\{p\}$, and both independences follow directly from the joins. The three roots $u,v,l$ are independent and their hub spokes are marked. Outside the second row their contacts in $D$ are respectively $A\cup\{s_u\}, H_0,B$, each independent with marked spokes (in particular $us_u$ has tip $q_0$). The hub has only $d_a$ left, marked via $c_a$, and it sees none of the three roots. This verifies the quartet. Neither the shared witness nor any of its supported edges has been removed.

## 4. Keeping the first row and dispensing with the hub

For the same infinite family use just $H$ and $Q\cup\{p\}$, again nonadjacent. Both rows are independent, sharing $p$. The first two lines are unchanged.

With only the second site, $E\subseteq R$. If $H_0$ is missed use $F$. If $A$ or $B$ is missed use $P+u$ or $P+x$ respectively, by Bare. Otherwise $H_0$ is hit and its bare joins exclude $A_0,A_2$ (here $A_0$ denotes the shortened part). Thus $A_1$ is hit and the bare join excludes $B_0$. Discard the selected points of $A_1\cup\{s_u,r\}$, at most seven. Insert all $t-10\ge11$ points of $B_0$. Their only neighbours in $D$ were in the excluded or discarded sets. This is intrinsically safe and accepts $P$, more than paying for four.

With both sites $E$ misses $H,Q$. Remove $z,r$ if present and insert all four points of $Q$. The remaining contacts of $Q$ in the selection lie in $A_1,B_1,\{s_u,s_x\}$, jointly independent, with all incident $Q$ edges supported by $z$ in $D$. Removing $z$ **from the selection** leaves that support intact. Thus the modified selection is intrinsically safe, gains at least two and accepts $P$. This pays five. All exchanges take place only in the comparison with $G$.

Both caps are sharp. The intrinsic $E_1$ of GuardFamily §4 has size $t+27=C-3$ and survives with neither site selected.

## 5. Checks and boundary

From this directory with Python 3.10+ and assertions enabled, the relevant control line from `python -B ../../JointRepair/guard.py` is

~~~text
Guard family 21 linked True order 101 input 51 profiles 52 52 52 repaired 51 marks 619 to 311 traces 45
~~~

Run `python -B verify.py` for $t$, output order, rerouted cap and fixed-first-row cap.

~~~text
21 88 48 48
24 94 51 51
32 110 59 59
~~~

The script checks transfers on all retained singletons and pairs, the exchange premises, clique exclusion and marked counts. It uses the pinned control's exact cap routine on the actual outputs with thirteen isolated padding slots subtracted. Equal open-neighbourhood classes are independent and any selected twin permits all its twins, so weighted branching on whole classes is exact. Each branch deletes a class or keeps it and forces out its bare partners, shortening incident forbidden triples to pairs. The control checks the resulting witness. These runs illustrate the paper results. No Lean compilation or conjectural computational exclusion is claimed.

The first missing implication in §3 is already the absence of edges between $H$ and $B$. Even with independent rows one still needs the quartet or a successful alternative menu. For §4 a simultaneous hit on $H_0,A,B$ need not supply a large replacement class, and reinserting $Q$ may cost more than two deletions. The local mixed losses and two paths alone have not been shown to imply either construction, especially with shared tips $J$. General two-site existence remains open here.

The base was `research/rr-joint-repair` at `6c673c32fa0c636a110600bbd9a2e112e86d5bea`. No later movement observed at the pre-publication check.
