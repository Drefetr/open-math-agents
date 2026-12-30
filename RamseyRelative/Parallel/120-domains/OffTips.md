# 120 supplement IV · Following the dispute outside the four tips

**Paper result.** Under the foreign-arm hypotheses of [Reuse §5](Reuse.md), direct reuse forces an independence gap of at least one on a common smaller domain. For a star of disputes at the reused label the gap to the graph with the added link constraints is exactly one as in §1. Under the one-contact condition of §3 one can follow a blocking arc by a second arc on actual maximum selections. The new disputed pair **cannot** be pinned by the reused label. The test in §4 excludes reuse if there is no such continuation. There are also simultaneous tests on all the first witnesses.

This is a conditional exclusion. The argument does not show that every first failure meets the one-contact condition, or that the resulting walk cannot leave the smaller domain.

## 1. A smaller domain with a rank difference

Use the [main note](README.md) and [Wings](Wings.md), with both actual remainders signable. Write $s=C-3$, $m=s-1=C-4$. Write $F_1,F_2$ for the restrictions of the chosen positive sides to $D$ and $K_2$ for the second full side. The reused private label $v_*$ belongs to wing 2. Assume direct positive pins at both arms as in Reuse §5, so $v_*$ misses both $u,x$ by clique freedom. A positive pin has positive base and two negative spokes on its witnessing side. The foreign paid pair is the one whose nine-row deletion misses $v_*$. Write $Z$ for the tips in $R$ of the active crossing between that pair and the ten, either $R\cap T_{uy}$ or $R\cap T_{xl}$.

Take an actual live projection $S$ of size $s$ on $F_1+h$, with $S\cap T=\{t\}$, avoiding $p,Z$ and $N_{K_2}(v_*)$. Thus $h$ was not selected. A top on the intermediate graph in Wings §3 suffices when it has these properties since it is also a top on $F_1+h$. Define
$$
 Y=R\setminus Z,\qquad U=Y\setminus N_{K_2}(v_*),\qquad S_0=S\setminus\{t\}.
$$
Write $N=U\cap N_G(v_*)$ and $L=E(G[N])$. Every edge of $L$ is positive in $F_2$ since the spokes are negative. Put
$$
 P=F_1[U],\qquad Q_2=F_2[U],\qquad P^*=P\cup L .
$$
Here and below an edge union retains the full vertex set. We do not assume $P^*$ is triangle-free.

**Rank lemma.** The ambient rank of $Y\cup\{v_*\}$ is $m$. Moreover
$$
 \alpha(P)=m,\qquad \alpha(P^*)\le m-1,\qquad \alpha(Q_2)\le m-1 .
$$

Indeed every ambient-safe set on that domain takes the ten's roots and the foreign paid pair. It is off both rows. The active crossing loses all its tips there, including at $v_*$ since this label misses both extra roots. Any other crossing has no surviving tip by [MixedRows §§1–2](../../JointRepair/MixedRows.md). This gives the bound $m$, attained by $S_0$, which is independent in $P$. Every independent set of $P^*$ takes $v_*$ since bare neighbours have been removed and every pair that would make a triangle with it is forbidden. An independent set of $Q_2$ also takes $v_*$, since all its positive contacts were removed. These are ambient statements using the two actual markings. The proof does not invoke criticality at rank $m$.

Thus **every** maximum set of $P$ contains a pair in $L\setminus P$, a second-side-only disagreement off $T$ pinned by $v_*$. This strengthens the single-projection test. One may exchange components among maximum sets on $U$ itself, even if the new sets cannot take $t$ back.

## 2. A star of pairs or disjoint pairs

Fix any such maximum set $A$ of $P$, initially $S_0$. Since $L[A]$ is triangle-free, either it contains two disjoint edges or it is a nonempty star. In the latter case let $d$ be a centre (either endpoint for a single edge), and put $B=A\setminus\{d\}$. Then
$$
 |B|=m-1=\alpha(P^*),\qquad B\cup\{v_*\}\text{ is an ambient top on }Y\cup\{v_*\}.
$$
In particular, if $A$ contains just one second-side-only edge in total then $B$ is maximum in $Q_2$ as well, for either choice of centre. The star condition alone does not imply this last assertion.

For a vertex $z\in U\setminus A$ witnessing a star edge $db$, clique freedom gives $z\notin N_G(v_*)$. Thus all its $P^*$ contacts are ordinary $P$ contacts. The same nonadjacency means that a tip of $db$ in $Y$ is automatically in $U$.

**Simultaneous expansion.** For every $P$-independent set $J$ of these exterior witnesses,
$$
 |N_P(J)\cap B|\ge |J|.
$$
Otherwise replace that neighbourhood in $B$ by $J$ in $P^*$. In particular all witnesses of a fixed edge are independent by clique freedom. Hence at most one witness in $Y$ of $db$ can have all its $P$ contacts in $A$ confined to $\{d,b\}$. For a single star edge such a witness must see **both** positions in $P$, by using both centres.

The same exchange gives, for *any* $P^*$-independent $J$ outside $A$ and any nonempty $L[A]$, the test
$$
 |M|+\tau(L[A\setminus M])\ge |J|+1,\qquad M=N_{P^*}(J)\cap A .
$$
Here $\tau$ is minimum vertex cover size. Delete $M$ and a minimum cover of the surviving pairs before adding $J$. This version includes the disjoint-pair case and the empty $J$.

## 3. A second step on maximum selections

Orient the disputes as in [Wings §4](Wings.md), from first-signing minority to second-signing minority on a two-dispute triangle, and both ways between opposite signs on a fully disputed triangle. The following proof only needs the local rules. For the private-terminal conclusions choose a closest pair as in [PrivateEnds](PrivateEnds.md).

**Exchange lemma.** Let $B$ be any maximum set of $P^*$ of size $m-1$. Suppose $z\in U\setminus B$ has precisely one $P^*$ neighbour $b$ in $B$ and $f=zb$ is first-side-only. Then
$$
 B'=B-b+z
$$
is also maximum in $P^*$. There is a triangle $zbc$ with $c\in B-b$ giving a directed step $f\to g$, where $g$ is second-side-only and belongs to $B$ or to $B'$ internally. Here $B-b+z$ denotes the exchange of one vertex. In particular $g$ cannot be pinned at $v_*$.

**Proof.** The set $B+z$ has $m$ points. Its only edge in $P^*$ is $f$, which is absent from $F_2$ and therefore outside $L$. If ambient-safe it would take $v_*$ and violate the rank lemma. Its only $F_1$-edge is $f$, a host mark since it is disputed. There is no host bare edge, so a triangle is compulsory. Every such triangle uses $f$, since $F_1$ meets them all. On $zbc$ the first side has only $f$ and the second has at least one of $bc,zc$. Either such edge gives the desired arc by the two- or three-dispute rule. The pair $bc$ is internal to $B$ and $zc$ to $B'$. Both sets avoid $L$. All possible pins at $v_*$ on $U$ are in $L$, since no positive spoke survives there. This proves the lemma.

**Application to the forced pair.** In the star case start at $e=db\in L[A]$. Follow any blocking triangle $dbz$ with $z\in Y$ and with $zb$ first-side-only. For instance, in a maximal intermediate graph of Wings §3, if $A$ remains independent there, $e$ has a blocking triangle, though its tip need not lie in $Y$. If the chosen triangle has $zb$ first-side-only, the step $e\to zb$ holds whenever $zd$ is common positive or disputed. In the remaining case $zd$ is common negative and $zb$ is the first minority, so this would not be a blocking triangle of the union. The one-contact test is
$$
 N_P(z)\cap(A-d)=\{b\}.
$$
Then the exchange lemma forces
$$
 db\ \longrightarrow\ zb\ \longrightarrow\ g .
$$
These three edges are distinct since the second triangle lies off $d$. The last pair is on a maximum selection of $P^*$ and on an ambient top with $v_*$. This is **not** an assertion of liveness at rank $s$ for $g$. If the disputed spoke in the first triangle is instead $zd$, one can interchange $d,b$ when $e$ is the only star edge. For a larger star that interchange requires checking the cover condition anew.

When $B$ is also independent in $Q_2$, the alternative $g=bc$ is impossible. Thus $g=zc$ and the exchange creates a new internal dispute on $B'$. In particular, when $e$ is the only disagreement inside $A$, the walk has to leave the original selection through $z$ and enter a different maximum selection at the next step.

## 4. Concrete exclusions and continuation

An immediate exclusion is a star with a blocking triangle meeting the one-contact test but no second-side-only edge off $L$ in the two indicated selections. In particular **if all second-side-only edges in $U$ are witnessed by the reused label**, a one-contact blocking triangle cannot occur. More locally, to avoid the contradiction there must be a $c\in B-b$ adjacent in the host to both $z,b$ with $bc$ or $zc$ second-side-only. An unrelated disagreement elsewhere on a selection is insufficient.

There is an additional bound even before comparing the signs. Suppose $L[A]$ consists of one edge $db$ and a tip $z\in Y$ has $N_P(z)\cap A=\{d,b\}$. Both spokes are marks in the host. Repeating the ambient argument for $A-d+z$ and $A-b+z$ forces triangles $zbc$ and $zdc'$ with $c,c'\in A\setminus\{d,b\}$. These two labels are distinct, or $d,b,z,c$ form a four-clique. Thus $z$ needs at least four host neighbours on $A$. This excludes all such witnesses with only two or three host contacts. The second step of §3 applies on each spoke that is first-side-only.

For a closest pair every displayed directed segment continues to a first-wing private pin by PrivateEnds §2. Its initial pair $e$ is already pinned by $v_*$ in the second wing. Inside $U$ no pair internal to a $P^*$-independent selection can be pinned by $v_*$. If the new $g$ has a second-wing minority witness there in the sense of a triangle with base $g$ and tip in the wing, the tip must be a **different private label**. Indeed the paid root has independent $D$ contacts and the extra root has independent contacts on $R$, which contains $U$. A second-wing witness at $g$ is not guaranteed. A triangle in $D$ can certify minority instead.

## 5. Continuing from a common maximum set

Suppose $B$ has size $m-1$ and is independent in both $P^*$ and $Q_2$. This is guaranteed for both choices of centre when $A$ has only one second-side-only edge. Take any $z\in U\setminus B$ with no $L$ contact in $B$ and no contact there common to $P$ and $Q_2$. Then **some** first-side-only edge $zb$ points to a second-side-only edge $zc$ of the same star at $z$, via a triangle $zbc$ with $b,c\in B$.

Indeed $B+z$ misses $L$ and has no bare edge, so the rank lemma forces a triangle. Its base within $B$ is absent on both sides. Each side must take one of the two spokes, and these choices are different. This gives the asserted orientation. Thus the obstruction persists even with several contacts. It does not specify $b$ unless the choices are restricted. In particular if every possible first spoke on such a triangle is reached from the original dispute, there is a continuation through the star. The pair $zc$ is off $L$, but claiming a maximum selection through it requires the exchange condition or another proof.

The same argument works for any $m$-set in $U$ avoiding $L$ and common positives. Some triangle must have a first-only and a second-only edge. With two disputes its common edge is negative, so the first-only edge points to the second-only one. With three disputes, take two of opposite signs and use the bidirectional rule.

**Simultaneous version.** Let $Z'$ be a set outside $B$ independent in both $P^*$ and $Q_2$, with no $L$ or common positive edges to $B$. Consider all triangles of $G[B\cup Z']$. To hit all of them by removing points only in $B$ costs at least $|Z'|$. Otherwise a surviving $m$-subset would violate the preceding paragraph. Each triangle has one internal edge on a shore, missing on both sides, and the two cross edges form a directed step as above. Thus this bound counts the cost of meeting actual directed steps. It cannot be checked just by counting all contacts. It applies, for instance, to a set of common tips of an edge after checking the two noncontact hypotheses.

There is also a global count on $U$. In any independent set $I$ of $(P\cap Q_2)\cup L$, at least $|I|-m+1$ vertices must be deleted to hit all directed steps arising from triangles of $G[I]$ (hit a step by deleting any of its three labels). Otherwise $m$ points would remain with no such step. This works even in the disjoint-pair branch of §2. In particular, if there are no directed steps away from $L$ and the common positives, the independence number of $(P\cap Q_2)\cup L$ is at most $m-1$.

For further steps keep the actual sets. At a second-only pair $g$ follow an outgoing arc to a first-only edge $f$. If $f$ joins a member of **any** known maximum set of $P^*$ to an outside point of $U$ having just that neighbour in the set, §3 applies again. The set need not contain $g$. If one endpoint of $g$ is outside the union of the two exchanged sets, the next pair is necessarily different from $g$. In particular, when $g$ itself is internal to the chosen set, the incoming triangle in this one-contact situation must be fully disputed to allow $g\to f$ at all, and reversal is possible. A repeated state gives no contradiction.

## 6. Combining the tests with live exchanges

Start with tops of the same $F_1+h$, including the site until projection. As in [Reuse §4](Reuse.md), independently exchange whole components of their symmetric difference. Keep projections of size $s$ missing $p,Z,N_{K_2}(v_*)$ and meeting $T$ just in the displayed $t$. These conditions just force individual shore choices. Apply the positive-contact filter to the resulting projection, even when one starting top has such contacts. The resulting sets minus $t$ are maximum sets on $P$. From this point one may also use component exchanges on $P$ between any known maximum sets of $P$. In particular these latter exchanges have no site or tip restriction to check again.

For each centre $d$ one may require $d$ in the resulting set and forbid joint selection of the endpoints of every edge of $L$ missing $d$. As in Reuse §4 these are binary clauses on the shore choices. For a fixed $db,z$ in §3, require $b$ selected and all other $P$-contacts of $z$ except $d,b$ absent. To exclude all continuations through $zb$, forbid each remaining candidate $c$ in §3. If these clauses admit even one exchange, it contradicts the cap. This tests for a contradiction without requiring the very first live projection to have a unique contact. For a common maximum set in §5 also forbid each $Q_2$ edge away from $d$. One can run the same component argument within $P^*$ at rank $m-1$ after the first exchange proves that rank is attained.

**Remaining obstruction.** There is no proof here that the relevant tips stay in $Y$, that some exchange makes the off-tip pairs a star, or that all second disputes and their further walks can be excluded. In particular a live selection at rank $s$ may give only smaller-domain maximum selections at the next step. The first-failure exclusion of all private-witness reuse remains open. The results are paper proofs, without new Lean compilation or a finite-order Ramsey certificate.

## 7. Local control

From the repository root run the standard-library replay.

~~~text
python -B RamseyRelative/Parallel/120-domains/off_tips.py
ambient 4 P, augmented P, second side 4 3 3
walk ab bz cz new set cdz
walk ab az dz new set cdz
second confined tip permits cdwz
~~~

[off_tips.py](off_tips.py) uses the five labels $a,b,c,d,z$ and private witness $v$ with triangles $abv,abz,bcz,adz$. The first positive edges on the five labels are $az,bz$, the second are $ab,cz,dz$. Thus $ab$ is pinned using negative spokes at $v$ in the second copy. Direct subset enumeration gives the ambient rank on the six labels and the three ranks on the five. Both choices of centre lead to the same new set but different disputed pairs. The last line tests the exchange obstruction alone by adding a second point with just the same two first-side contacts, independent from $z$. It gives a four-set in the augmented graph, violating the required bound of three. The control checks the local deductions. It has no full wings, global extremality or first-failure claim.
