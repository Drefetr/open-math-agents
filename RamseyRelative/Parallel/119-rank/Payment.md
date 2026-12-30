# Excluding the common witnesses of Obstruction

This closes the mechanism of [Obstruction](Obstruction.md) in two ways. First, at first-failure order a tight host surviving the full guard has **more than $4r$** points in $W_0$. Four neighbourhoods cannot cover it. Second, even an arbitrarily large family of common witnesses joined by bare spokes to all of $H$ can be dealt with by a same-order repair when it supplies all support for a compulsory pair. The repair changes the exterior **before** the completion. The former no-addition proof concerned the unchanged bare spokes.

These are paper proofs. Use the hypotheses and notation of [119](README.md) with $X$ fully guardable. Write $H'=H-\{p\}$, so $U=B\cup H'$. For the order argument take $C$ least failing, $n=M(C)+1$ and globally minimum marks at that order and cap. Smaller-cap induction supplies order only. The repair itself also works on local hosts.

## 1. A bound at the original ranks

**Theorem.** Either $r+g\le C-5$, or the fifteen-site construction gives a strict same-order mark decrease at cap $C$, or
$$
 |W_0|\ \ge\ 4r+2g-7+\big(M(C)-7C+25\big)>4r .
 \tag{1}
$$
In particular for the four-neighbourhood cover mechanism the first two alternatives suffice. The result holds for any cover by four ambient-safe sets, without requiring independent sets or unsignable shores.

**Proof.** By [119 §2](README.md), $r+g\le C-4$. Take equality and suppose the unedited full-guard construction violates the cap. Its trace gives simultaneous tops on $W_0,U$ accepting $p$. By [Tight §1](Tight.md),
$$
 g\ge 1+\max(|H'|,|B|),\qquad |U|\le 2g-2.
$$
Also $|H|\ge4$. Indeed on $D-H$ the four paid roots return, so $n-15-|H|\le M(C-4)$ by smaller-cap comparison. Use $\Delta_4\ge18$ from [MixedRows §§1–2](../../JointRepair/MixedRows.md). Thus $g\ge4$.

Fix a full guard on $X$ without extensions. The three independent sets
$$
 S_0,\qquad A\cup S_6,\qquad Q\cup S_{12}
$$
accept respectively six, five and four roots. The first avoids every old crossing class on $R$. The second is on $R$ and misses $B,H$, so omit $u$. The third is on $D$ and misses $H$, so use both paid pairs. These three disjoint sets partition $A\cup Q\cup X$, giving
$$
 |A|+|Q|+|X|\le 3C-15.
$$
Subtract this from $n=16+|A|+|Q|+|X|+|U|+|W_0|$. We obtain
$$
 |W_0|\ge M(C)-3C-|U|\ge M(C)-3C-2g+2,
$$
which is (1) since $r=C-4-g$.

For the sign of the last term use comparison through twelve from [111 §1](../111-synthesis/Bridge.md) and the achievable orders from [111, Additional](../111-synthesis/Additional.txt), line “Achievable”, with the merge inputs there. For $13\le C\le43$ their lower bounds, in order, are
~~~text
66 73 81 91 97 105 109 121 125 129 150 159 163 176 180 193
200 210 220 224 228 233 238 243 249 255 264 270 277 287 297 301
~~~
Each is at least $7C-25$. For $C\ge44$ take a disjoint union at ranks $C-31$ and 31, gaining at least $220>7\cdot31$. This proves the assertion for all required ranks without computing any new Ramsey endpoint. Finally every ambient neighbourhood is safe by clique exclusion and the central witness. Each meets $W_0$ in at most $r$ points. $\square$

**Consequences.** In Obstruction the three $Z_i$ cover $W_0$ by their neighbourhoods. Independently all of $W_0$ sees $Q$, of size at most four. Either property alone is excluded. More generally at least $2g-7+M(C)-7C+25$ vertices of $W_0$ miss the neighbourhoods of any four specified points. If, for a fixed $b\in U$, all common-neighbour obstructions to joining $b$ into $W_0$ in the unedited exterior use at most four witnesses in total, that many points have individually legal joins before any guard extension. No assertion that they can all be joined simultaneously is needed.

## 2. Paying for an erased spoke

Here is a repair that works even without the size bound. Take the exterior $F=G[D]$, optionally after any safety-projecting thinning from [119 §1](README.md). Use one fixed full guard. Choose $h\in H$ and
$$
 Z\subseteq X\cap N_F(h).
$$
Delete the spokes $hz$ for $z\in Z$, even if they are bare. Call the result $F_1$. Require that every $z\in Z$ is joined by bare edges to **all** of $H-\{h\}$ in $F_1$. One may also fill missing edges from $Z$ to $H-\{h\}$ to meet this requirement if the additions make no triangles and preserve site legality. For example it suffices that $Z$ is independent and each such pair has no common neighbour in $F_1$. The two classes are independent, so no triangle can use two or more additions. Since $Z$ belongs to the auxiliary guards and $H$ to its own group, no final row contains both endpoints.

In this resulting graph $F_2$ recompute common neighbours and complete the missing $H,B$ pairs with none. Call the result $F_3$. Install the fifteen sites and guard rows of 119. No triangle uses a completion edge by independence of $H,B$ and the common-neighbour test. The site rows remain independent and adjacent sites still have disjoint rows. Thus the graph is $K_4$-free, has order $n$, and all its marks are inherited from $G[D]$. At least $yv$ is lost.

**Payment lemma.** Any violation still gives an original ambient trace of size $q=C-4$ on $W_0\cup U$ with $p$ adjoined separately. Every selected $H,B$ pair including those at $p$ has a common neighbour in **$F_2$**.

Indeed let $E$ be the selected exterior and $k$ the selected site count. If no erased pair is selected, $E$ is intrinsically safe in $F$. Every selected original edge is still present, no addition has promoted a bare edge, and every lost triangle from the spoke deletion uses a deleted pair. The thinning projects back to $G[D]$. Apply the ordinary [119 §1](README.md) proof. The selected $H,B$ pairs pass the witness test by completion, including pairs that were edges in $F_2$.

Otherwise $h,z\in E$ for some $z\in Z$. By the retained bare edges $h$ is the **only** selected point of $H$. Now $E-\{h\}$ projects back to intrinsic safety in $G[D]$ by the preceding argument. It takes $y,v,w,l$. With $Q$ missed, we may also take $u$ if $A$ is missed and $x$ if $B$ is missed. These are precisely the paid returns of [Bare §2](../../JointRepair/Bare.md) with $H$ missed. Dropping $h$ changes none of the $A,B,Q$ hits. Here are the unaugmented site maxima with $H$ hit and the available numbers of roots after dropping $h$.

| $Q$ hit | Neither $A,B$ | Only $A$ | Only $B$ | Both |
|---|---|---|---|---|
| No, sites | 4 | 4 | 4 | 3 |
| No, roots | 6 | 5 | 5 | 4 |
| Yes, sites | 3 | 3 | 3 | 2 |
| Yes, roots | 4 | 4 | 4 | 4 |

The old graph therefore accepts at least $k+1$ roots after losing one exterior point. This rules out a violation even if several erased spokes have both ends selected. This is why the erasure need not project arbitrary safe sets without a loss. $\square$

## 3. Which witnesses can still obstruct the repair?

Assume $r+g=q$ and the original full-guard output fails. Call a point compulsory if it lies in every ambient maximum of $U$. By Tight §1 at least one $b\in B$ is compulsory, and similarly on $H'$. This is the elementary intersection-on-one-shore, union-on-the-other operation in the bipartite bare graph of $U$.

Choose any compulsory $b$ and take $h=p$ or a compulsory point of $H'$. In $F$ put
$$
 Z=N_F(b)\cap N_F(h).
$$
For $h=p$ this lies in $X-N_G(u)$ by bareness of $up$, independence of the two shores and $W_0$ missing $U$. For other $h$ require $Z\subseteq X$ as an extra hypothesis. If §2 applies, the output **repairs**. Indeed $b,h$ have no common neighbour left in $F_2$. All their original witnesses lost the spoke to $h$, and the optional new edges have neither $b$ nor $h$ as endpoint. Yet a violation would have to select both by the payment lemma and $r+g=q$. This contradiction is at the original ranks. It uses no common $W_0$ selection across guards.

In particular the number of bare universal witnesses is irrelevant. If they supply every $p,b$ witness for even one compulsory $b$, deleting all their $p$ spokes suffices. A wider necessary condition for survival is as follows. For **every** compulsory $b$ and every permitted thinning $F$, the set $Z=N_F(p)\cap N_F(b)$ must contain an edge or there must be $z\in Z$, $h'\in H'$ and $d\in D$ with $zd,h'd$ present in $F-pZ$ (meaning deletion of the indicated spokes only). Otherwise the independent-set completion in §2 applies. Thus a nonempty list of isolated common witnesses at $p$ alone no longer suffices.

In the family of Obstruction, $N_D(p)=\{Z_0,Z_1,Z_2\}$ and these three points see all of $H'$ by bare edges. Delete the three spokes. Completion then adds exactly $pB$, all bare. The old violating set loses $p$ and still takes the four sites, attaining $C$. The payment lemma gives the upper bound since no selection can now hit both $p$ and $B$. This particular application does not even need to identify compulsory vertices.

## 4. A separate use of global mark minimality

There is an even shorter repair on the original family. In the **ambient** link of $p$ the component containing $vw$ is just that edge. Delete $pv$. The only triangle destroyed is $pvw$ and $pw$ is now bare. Every new safe set was safe before, order is unchanged and two marks disappear. The attaining selection in Obstruction §4 uses $v$ and misses $w$, so still attains $C$.

More generally in a minimum-marked failure every $h\in H$ has $vw$ in a nonbipartite component of its ambient link. Otherwise delete the spokes from $h$ to one shore of that component. Every destroyed triangle has a retained spoke now bare, giving the same projection. This uses ambient marks and does not follow merely from inspection of $D$.

There is a joint restriction from the price rows. Every $h\in H$ must see a private tip of $yv$ missing $w$ or a private tip of $wl$ missing $v$. Indeed some link neighbour must leave the edge $vw$ at $v$ or $w$. At $v$ such a point belongs to $T_{yv}$. To see this, $y$ misses $h$, the old contacts outside the mate and tips have the singleton exclusive cover $w$ by [MixedRows §3](../../JointRepair/MixedRows.md), and the leaving edge avoids $w$. The hub and all other tips seeing $w$ miss $h$ by independence of $T_{vw}$. The remaining tips are private by the exact intersections. The same argument holds at $w$. By the signing argument of [Reopening §2](../../JointRepair/Reopening.md) at least one private tip on each side sees both $v,w$. Of at most four private tips per side, at most three per side therefore remain available to meet $H$. The family has none available.

## 5. Nonuniversal contacts after completion

[Split §§1–4](Split.md) extends the repair to contacts that can coexist with other tips. Fix the completed full-guard output $K$ at equality and a compulsory $b\in B$. If $K$ violates, partition its common witnesses at $p,b$. For each witness erase one of the two spokes, then ensure $pb$ is present and bare. This time the edit follows completion. It uses just one partition for the entire graph.

**Consequence.** Either $r+g\le C-5$, a same-order repair exists, or for every such choice there is one common witness $z$ and two possibly different safe $C$-sets off $p,b$ in $K$ containing $z$. One set must hit both $H'$ and $A\cup Q\cup J$. The other must hit $(B-\{b\})\cup Q$. Each must satisfy the corresponding site and rank tests in Split. In particular, if each common witness has at most $g-1$ points in $(A\cup Q\cup X\cup U)-\{b\}$ outside its bare neighbourhood in $K$, erasing all the $p$ spokes to the common witnesses repairs in the equality case. With at most $g-2$ points every split repairs.

The proof uses minimal sets of erasures separately at each endpoint. It permits marked spokes and does not transfer any selection between guards. [Split §5](Split.md) gives a family with nonuniversal witnesses where the missing contacts cannot simply be filled as bare edges. Excluding the two-sided obstruction in general remains open.

## 6. Scope and replay

These are paper results with no new Lean claim. From this directory run the following with Python 3.10 or later. [pay.py](pay.py) imports the [obstruction checker](obstruction.py), then enumerates all compatible independent site subsets in each hit pattern, computes the spoke edits and completion, recomputes marks, audits clique exclusion and checks attaining sets. The order check verifies the arithmetic on the cited inputs. The upper cap proofs are in §§2–4.

~~~text
python -B pay.py
order 243 prices 10 9 9
W0 108 X = beta 36 r 72 g = g_star 69 cap 145
protected edges 182 legal cross pairs 0 witness size 146
marks 1430 to 1142
order arithmetic 13..43 and step 31 OK
H hit, Q hit 0 maxima 4 4 4 3
H hit, Q hit 1 maxima 3 3 3 2
erased 3 completed 10 marks 1142 attained 145 old violation blocked
direct repair marks 1428 attained 145

python -B pay.py 12 60
order 549 prices 10 9 9
W0 408 X = beta 36 r 192 g = g_star 73 cap 269
protected edges 182 legal cross pairs 0 witness size 270
marks 1442 to 1142
order arithmetic 13..43 and step 31 OK
H hit, Q hit 0 maxima 4 4 4 3
H hit, Q hit 1 maxima 3 3 3 2
erased 3 completed 12 marks 1142 attained 269 old violation blocked
direct repair marks 1440 attained 269
~~~
