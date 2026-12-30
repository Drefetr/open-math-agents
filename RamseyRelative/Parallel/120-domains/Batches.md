# 120 supplement V · Simultaneous exchanges on the full common domain

[OffTips](OffTips.md) follows an off-tip dispute when an exchange has a single contact in a smaller domain. Here we allow disjoint disputed pairs, arbitrary contacts and walks anywhere in $D$. The main device is to minimize a set of conflicts at a **full ambient top**. A directed walk is charged at its two end edges only. Its intermediate edges need not stay in the selection, the smaller domain or even the union of the exchanged selections.

**Result.** With the direct reuse and live-selection hypotheses below, there is a nonempty graph $H_*$ of off-tip disputes retained from the original projection. For any nonempty batch $J$ of their exterior tips, one must pay at least $|J|+1$ old vertices to clear the return conflicts, common positives and directed walks of §3. In particular if clearing the first two costs $r$ and all remaining walks can end only at the reused witness, then
$$
 |J|+1\le r+\tau(H_*).
$$
The sharper test charges only endpoints which can actually be reached after the deletions. This excludes simultaneous reuse under the criteria in §§4–5. An unconditional contradiction is still missing.

## 1. Assumptions and directions

Use [README §§1–2](README.md), [Wings](Wings.md) and [Reuse §5](Reuse.md). The ambient host has safe cap $C$ and $D$ has ambient rank at most $s=C-3$. Fix the two full signings, with positive restrictions $F_1,F_2$ on $D$. Their bare edges there are the host bare edges, kept on both sides. A common positive is any edge present in both restrictions. A first-only or second-only edge is present in just that restriction. A pin by $v_*$ in wing 2 means a minority base in its triangle with $v_*$ in the second signing.

Assume direct positive pins by $v_*$ at both arms, hence $v_*$ misses both $u,x$. The foreign paid pair $P$ is the pair whose row misses $v_*$. Write $B_0=\{u,x\}\cup P$ and $Z$ for the old tips in $R$ of the crossing between the ten and $P$. Use the live projection $S$ of [OffTips §1](OffTips.md). It is an independent $s$-set in $F_1$, avoiding $Z,p$ and all positive contacts of $v_*$ on its own full side, with $S\cap T=\{t\}$. As there, put $A=S-\{t\}$. The argument only needs such an $A$ of size $C-4$ in $R$ avoiding $Z$ and those positive contacts. Thus it also works after any of the smaller-domain top exchanges there.

Use the dispute graph on $D$ from Wings §4. On a triangle with two disputes direct the first minority toward the second minority. For three disputes join the minority to the other two in both directions. Use all these arcs, including ones leaving the smaller domain. The first-failure argument below works for any fixed signings. For conclusions about extending the walks to private pins use a closest pair as in [PrivateEnds](PrivateEnds.md).

Flipping a forward-closed set of disputes from the first signs to the second gives a valid intermediate side $F$. Indeed, on a triangle with two disputes it is forbidden to flip just the first minority, and on a triangle with three we flip all or none. One dispute alone can be flipped freely on its triangle. Every such side hits the triangles, is triangle-free, and keeps the host bare edges. Against $F_2$ the remaining dispute graph is precisely the induced graph on unflipped disputes. This follows from the same cases. A further forward-closed flip there gives another intermediate side. We do not require extension of these sides to either wing.

## 2. Minimize the conflicts jointly

The set $A\cup B_0$ is an ambient top of size $C$ by the simultaneous pair return in OffTips §1. Adding $v_*$ creates only triangles on pairs of $A$ in its link. In fact $v_*$ misses the ten's roots, and is off the foreign row, so it has no bare contact or mixed triangle with the foreign pair on this selection. To check a triangle with one foreign root and an old point one need only test an adjacent pair with $v_*$, marked by that root. The positive-contact exclusion rules out bare contacts to $A$. Write $H_0'$ for the graph of the offending pairs. It is nonempty by the cap. All its edges are second-only, positively pinned at $v_*$, and lie outside $T$.

Choose an ambient-safe $C$-set $X\subseteq D\cup B_0$ satisfying the following two conditions.

* $X_D=X\cap D$ is independent in some intermediate side $F$.
* All violations on adding $v_*$ are triangles based on edges of $H_0'$.

Minimize by inclusion the set $H_*$ of actual violations, identified with their bases. Existence follows from the initial top. No order on $X$ is prescribed beyond these conditions. In particular $X$ can lose one of the four roots, since $|X_D|\le s$ forces at least three to remain. Every vertex of $X$ adjacent to $v_*$ has a marked spoke to it. Keep **all** the edges of $H_*$ even when they are disjoint.

Two properties will be used.

1. No ambient-safe $C$-set of the allowed kind can give a proper subset of $H_*$. This also applies to any larger ambient-safe candidate whose conflicts are a proper subset, by the cap itself.
2. Every second-only edge on $X_D$ pinned in wing 2 by $v_*$ belongs to $H_*$. Conversely all edges of $H_*$ remain disputes between $F$ and $F_2$, since they are absent from $F$ by independence.

The same construction can be made in **any** fixed domain between $D\cup B_0$ and the full host minus $v_*$. The four-root count is then lost. Section 6 gives the version for excursions through the rest of the host.

## 3. Exact test for a batch of witnesses

In this supplement $J$ denotes a batch, independently of the notation for shared tips in README. Take any nonempty set $J\subseteq D$ of tips of edges of $H_*$. Each lies outside $X$, since $X$ is safe, and misses $v_*$ by clique freedom. Repetitions of a tip count once. For $K\subseteq X$ consider
$$
 X'=(X\setminus K)\cup J,\qquad I=X'\cap D .
$$
Test the following.

* **Root conflicts.** There is no host bare edge or triangle in $X'$ involving a retained label of $B_0$.
* **Common edges.** No pair of $I$ is present in both $F$ and $F_2$.
* **Directed walks.** In the remaining dispute graph there is no directed path from an edge in $(F\setminus F_2)[I]$ to an edge in $(F_2\setminus F)[I]$. Brackets restrict both endpoints of the edge to $I$. Only the start and end edges are restricted. Paths may use all vertices of the dispute graph.

The last two tests are equivalent to independence of $I$ after some further forward-closed flip. One must flip all starts and leave all ends unchanged. Take the forward closure of the starts. This proves sufficiency, and necessity holds for this family of flips. In particular each start touches $J$ since $X_D$ was independent. Multiple contacts are tested together. No claim is made that the flips list every signing.

**Exchange bound.** If all tests pass then $|K|\ge |J|+1$. Indeed the flip makes $I$ ambient-safe and the first test deals with all other conflicts. Since at least one tip was inserted, at least one end of its old base has been removed. Adding $v_*$ creates no new violations involving $J$, so the new set of violations is a proper subset of $H_*$. If $|K|<|J|$ the host cap fails, and if $|K|=|J|$ minimality fails.

Here is an equivalent covering formulation. Each root conflict on $X\cup J$ contributes the set of its old positions in $X$. Do the same for each common edge, and for the union of the two endpoint pairs of each reachable start and end. At least $|J|+1$ old labels are needed to meet all these sets. An empty set means that the exchange is impossible even after deleting all old labels. Paths sharing end edges incur no spurious multiplicity. One reachability computation suffices before varying $K$ since the intermediate edges need not survive in $I$.

## 4. Paying for exits and excluding reuse

Fix a deletion $K_0\subseteq X$ clearing root conflicts and common edges for $J$. Let $E$ be the graph on $X_D\setminus K_0$ consisting of those edges of $H_*$ still reachable as ends from remaining starts. If **all** reachable ends are pinned at $v_*$, they are precisely these edges. Indeed no endpoint pair touching $J$ can be pinned there, and property 2 of §2 applies to all old endpoints. Deleting a minimum vertex cover of $E$ therefore passes all three tests. Consequently
$$
 |K_0|+\tau(E)\ge |J|+1. \tag{1}
$$
If the left side is at most $|J|$, a reachable end not pinned by $v_*$ is compulsory. If there is no such end, reuse is impossible. More quantitatively, at least $|J|+1-|K_0|-\tau(E)$ additional old positions must be needed to hit the remaining walk constraints after paying that cover. The bound concerns a **cover**, not the number of paths.

For a clean batch (no common edges or root conflicts), if $H_*$ is a matching of $k$ pairs and $|J|\ge k$, a different end is forced. The same conclusion holds for any graph of cover number at most $|J|$. One need not choose one distinct witness per pair. For instance two distinct clean tips of the same edge already suffice against a matching of two, even if the other pair has no available tip in the batch. For smaller batches use $E$ rather than all of $H_*$. In particular if the only reachable reused ends meet one fixed vertex, a single clean tip suffices.

**Exits from the smaller domain.** An exterior tip of $H_*$ cannot have been removed just by the positive neighbourhood of $v_*$, since it misses $v_*$. It can be in $T,\{p\},Z$, and no such label was excluded from §3. All root conflicts can be paid for by deleting the retained members of $\{u,x\}$, at most two labels for the **whole** batch. Indeed after a successful independence test the foreign pair returns to the old selection in $D$ by its row. More directly, no bare contact, link edge or common tip obstructs this pair on $D$. Root conflicts involving $v_*$ do not arise since the new labels miss it.

Thus a batch without common positive edges, even with exits, forces a different end if its size is at least $\tau(H_*)+2$. If just one extra root is retained the surcharge is at most one. If both are retained then $X_D$ misses $T$ and $p$ by safety. For $J\subseteq R$ one need pay only the extra root at the foreign crossing, or neither when that crossing has no tip on the new selection. This uses the same inactive-crossing and independent-contact tests as the original four-root return. In general the exact root conflicts in §3 give the smaller cost directly.

A common edge with one new end costs its old end, counted only once. A common edge within $J$ precludes this particular batch. For the tips of **one** fixed edge there is no such internal cost, since they are independent by clique freedom.

## 5. Actual triangle steps when there are many contacts

There is a second minimization which does not require a vertex deletion for every common edge. Independently repeat §2 **without** the independence condition on $X_D$. Retain the requirement that all violations on adding $v_*$ be based in $H_0'$. Denote the resulting top and graph again by $X,H_*$. They may differ from those of §2. Use the original $F_1,F_2$ on $D$.

For $J$ as before, take all actual host bare edges and triangles on $X\cup J$. Intersect each with $X$. Hitting these sets requires at least $|J|+1$ positions by exactly the strict-decrease argument of §3. In this version the only test after deletion is actual ambient safety. Each constraint touches $J$.

Separate three kinds of costs.

* Pay for conflicts involving retained roots, and for bare edges in $D$.
* Pay for triangles in $D$ containing a common positive edge. It suffices to hit the triangle, even if the common edge itself remains.
* Each remaining triangle in $D$ contains an actual directed step from a first-only edge to a second-only edge. Both sides hit the triangle, and there is no common positive. With two disputes the common edge is negative, and with three the rule is bidirectional between opposite signs.

If some remaining step ends at a base not pinned by $v_*$, this gives a different end. Otherwise, each remaining triangle must be $zab$ with $z\in J$ and $ab\in H_*$, since $J$ misses the private label. Only edges of $H_*$ actually witnessed by members of $J$ need be covered. Write $H_J$ for those edges after paying the first two costs by deleting $K_0$ from $X$. We have proved the following alternative:
$$
 \boxed{\quad |K_0|+\tau(H_J)\ge |J|+1
 \quad\text{or a remaining directed step ends away from }v_* .\quad}
$$
Here the different end can be internal to $X$ or incident to an incoming tip. It need not lie in the smaller domain. When the first edge of the step is reachable from an original dispute, concatenate the walk. Otherwise this is a new step, not necessarily a continuation of that particular walk. The reachability test in §3 handles the longer paths separately.

In particular, if a single tip $z$ incurs no cost in the first two groups and no different end occurs, it has to witness **two disjoint surviving bases**. Indeed a triangle-free graph with no two disjoint edges is a star up to isolates. More generally a batch with zero initial cost needs cover number at least $|J|+1$ on its witnessed bases. When $H_*$ is a matching, the corresponding incidence graph of tips versus bases has strict expansion on every nonempty subbatch with these hypotheses. Each such subbatch touches at least one more base than its size. Thus a closed collection of $k$ disjoint pairs cannot pay for $k$ such tips. The statement depends on distinct tips, not distinct incidence flags.

### A capacity bound from first-failure criticality

For either minimization, the following condition uses the original signing of wing 2. Let $V(H_*)$ mean just the endpoints. Each negative spoke $v_*a$ to an endpoint requires a minority triangle in that signing. Indeed the negative side is a rank-$q$ extremizer for $q=C-2$ and is edge-critical by [README §2](README.md). Erasing a mark which is not minority would leave every triangle and bare edge hit, contradicting criticality and the ambient cap of the remainder. Consequently there must be a position $w$ with $v_*w,aw$ both positive. It is **outside $X$**. Otherwise adding $v_*$ to $X$ violates the triangle $v_*aw$, whereas every allowed violation has two negative spokes.

Set
$$
 W_a= N_{K_2}(v_*)\cap N_{K_2}(a)\setminus X .
$$
Here $K_2$ is the original full positive side, not an intermediate side. Choosing any $w_a\in W_a$ gives a proper colouring of $H_*$, since a witness shared by adjacent endpoints gives a four-clique with $v_*$. Thus for every subset $I$ of endpoints,
$$
 \left|\bigcup_{a\in I} W_a\right|\ge \chi(H_*[I]).
$$
All the candidates on $D$ are **outside** $U$ of OffTips §1. In the wing itself the extra root misses $v_*$, and the only candidates are the paid root and the other three private labels. If the private labels are independent, at least one endpoint of every retained base must use a candidate in $D$.

**Simultaneous outside witnesses.** Use the ambient minimization and suppose all remaining steps after paying $K_0$ end at pins by $v_*$. Put $Y=(X\setminus K_0)\cup J$. For each $z\in J$ let $H_z$ consist of the surviving bases it witnesses. On every remaining triangle $zab$ the **only** second positive is $ab$. Indeed each second positive would be second-only and the end of a directed step on that triangle. Neither spoke could be such an end since $z$ misses $v_*$. In particular both spokes are negative. No remaining triangle can use two new labels.

For each endpoint $a$ of $H_z$, criticality now gives
$$
 W_{z,a}=(N_{K_2}(z)\cap N_{K_2}(a))\setminus Y\ne\varnothing .
$$
In fact every positive witness lies outside $Y$. A witness in $Y$ would give a triangle through $z$ with a positive spoke. For a witness in $D$ this contradicts the preceding classification, and a retained root would contradict the first payment. Thus even other incoming tips are unavailable. The candidates for $v_*$ above also miss $J$. The colouring inequality applies to $W_{z,a}$ on $H_z$ for each $z$, without a matching hypothesis.

One can pool these tests. Make a graph whose vertices are the distinct negative spokes just tested (including those from $v_*$), joining two when they share an endpoint and their other endpoints are adjacent in the host. Give each its indicated list of external positive witnesses. Choosing arbitrarily from the lists is a proper colouring by clique freedom. In particular any induced subgraph needs a union of lists at least its chromatic number. This tests multiple contacts at either end. It does not require different colours for $za$ and $v_*a$, since $z$ misses $v_*$.

### Walks entering from outside the exchange

For each $z$ let $A_z$ consist of endpoints of $H_z$ with $za$ first-positive. This is a vertex cover of $H_z$, since the first signing misses every base. Each such spoke is a start of a step $za\to ab$ for every incident base $ab$ of $H_z$. Take **any** witness $w\in W_{z,a}$. If $w\in D$, at least one of $zw,aw$ is second-only, since otherwise the first signing contains the triangle $zaw$. Each second-only edge $e$ among them gives
$$
 e\longrightarrow za\longrightarrow ab .
$$
Indeed $za$ is the second minority on $zaw$, and with just two disputes the other dispute is the first minority. Thus the walk starts on an edge touching a label outside the exchange, even when every step tested inside it ends at the reused label. Reverse the comparison of the two signings to read the walk outwards. No claim of forward reachability from $ab$ in the original direction is needed.

More precisely, remove from $A_z$ those $a$ for which such an incoming walk is supplied in $D$. All remaining $a$ require wing witnesses. The paid root cannot witness an edge of $D$ and the extra root cannot witness $za$ for $z\in R$, since $a\in R$ and its link there is empty. The reused private label misses $z$. Hence for $z\in R$ the remaining induced graph must be colourable by the **other three** private labels adjacent positively to $z$, with the list at $a$ further restricted to positive neighbours of $a$ outside $Y$. For $z$ elsewhere in $D$ allow also the extra root. The bound follows by the same four-clique argument. In particular if $z\in R$ has no such private contact then incoming walks occur at a vertex cover of its bases, hence at at least two distinct spokes when it alone has zero costs and no different end. When both spokes on a base are first-positive the last step is reversible, and the two walks meet in the same strongly connected component at their last steps. Their incoming edges need not belong to that component.

## 6. Excursions outside the comparison graph

For the ambient minimization one can allow $X$ anywhere in $V(G)\setminus\{v_*\}$, still demanding that the violations at $v_*$ are based in $H_0'$. The initial top is unchanged, so a minimum exists. For this choice take **any** nonempty batch of tips of retained bases other than $v_*$ in the whole host. As before they are outside $X$ and miss $v_*$. The same $|J|+1$ bound holds for actual conflicts on $X\cup J$ by the same proof. Any conflict not fully in $D$ is now a cost to meet by actual old positions, not an arc inferred from a nonexistent signing outside the comparison graph. The four-root surcharge from §4 cannot automatically be used for this global choice.

In particular, for a single tip, the constraints on $X$ consist of singleton bare contacts and the edges among its contacts on $X$. They must have cover number at least two. If it has no bare contact, it must see two disjoint edges on $X$, since the neighbourhood is triangle-free. One of these need not be the originally chosen base. This conclusion applies to tips in a private wing or at other deleted labels.

For paths in the enlarged graph of [PrivateEnds](PrivateEnds.md), the closure test of §3 can alternatively start with a closest completed pair there. Use the same minimization with intermediate sides obtained on that enlarged graph, projecting only onto $D$ for the independence condition. Paths then run on the enlarged graph, while their tested ends remain in $D$. The proof is identical because the projection still splits every triangle of $D$. The root tests continue to use the **host**. No edge between the two auxiliary root pairs has been presumed signed.

## 7. Scope and deterministic controls

These are paper implications. The first remaining obstruction is a batch with too few distinct tips for the cover, or enough contacts to pay the deficit. Incoming witnesses can still be supplied externally. A different end of a walk may also lead to another private constraint. There is no proof here that every first failure violates one of the tests, nor that every possible reuse supplies the initial live projection. No Lean compilation or fixed-order search is claimed.

Run [batches.py](batches.py) from the repository root with assertions enabled.

~~~text
python -B RamseyRelative/Parallel/120-domains/batches.py
excursion 5 steps, 7 hybrids, 128 subsets
tips 1 cost 2 safe maximum 4
tips 2 cost 2 safe maximum 5
~~~

The square of the path on $0,\ldots,6$ has successive path edges alternately first-only and second-only. The length-two chords starting at odd positions are common positive, the others common negative. The script checks the exact arc set and compares the closure test with direct enumeration of all forward-closed flips for every subset. On $\{0,1,5,6\}$ no induced step survives but the two disjoint edges are linked by the full walk.

The other control joins a matching of two edges to an independent set consisting of $v_*$ and one or two tips. On the domain omitting $v_*$ the first side takes all spokes and the second takes the matching, with negative spokes also at $v_*$ in the full second signing. The script checks clique freedom, split triangles on the comparison domain, the steps and the cover cost by enumeration. With one tip the four matching endpoints are the unique safe four-set avoiding $v_*$. Both bases are needed and the strict exchange bound is tight. With two tips removing one endpoint per base permits both tips and $v_*$ together, raising the maximum to five. Neither example supplies the required positive witnesses for negative spokes. These are local controls only.
