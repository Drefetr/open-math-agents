# Assigning shared contacts once for an entire family of bases

**Main result, Section 7.** After any rank-dropping opening in the stated range, even a cover by originally safe bases at the least Ramsey depth must have more than $C\exp(\sqrt{\log C}/16)$ members. The proof combines a random allocation with a fractional cover on physical omissions. A hypothetical short cover forces enough compatible swaps on one base to exceed its own covering capacity.

There is no need to bound the intersections of the bases in [SparseSites](SparseSites.md). At a smaller opening scale we can even have **more bases than fit disjointly**, with the same least Ramsey depth. The remaining restriction for the unmodified construction is on how much of the host the union covers. A second construction gives an obstruction on the covered vertices themselves.

## 1. Escape at arbitrary overlap

Use one four-clique-free graph $G$ of maximum order $n=L(C)$ at the least failure, with safe rank $C$. Safety forbids triangles and bare edges (edges with no common neighbour). As in [RankLoss](RankLoss.md), neighbourhood safety gives $\Delta(G)\le C$ and classical Ramsey growth gives $n=\Theta(C^2/\log C)$. No weighted independence estimate is needed.

Put $l=\log C$, $F=\exp(\sqrt l/16)$. Open any $k\le F$ vertices to obtain the induced graph $H$. Let $b$ be least with $M(b)>k$, where $M(b)=R(3,b+1)-1$. Prescribe **any** $q\le CF$ originally safe bases $B_i$ of deficits $a_i=C-|B_i|\le C^{3/10}$. The bases may meet the opening. For all sufficiently large $C$, if
$$
                 |V(H)-\bigcup_i B_i|\ge 2n/F,                     \tag{1}
$$
there is an inclusion-maximal intrinsically safe $T$ in $H$ with
$$
          C-|T|<b,\qquad |T\cup B_i|>C\quad\text{for every }i.        \tag{2}
$$
In particular any covering family at these parameters must cover all but $o(n)$ vertices. A base covers $T$ here when $|T\cup B_i|\le C$.

We will also prove the following **necessary obstruction even at full union** if there is no such $T$. There is a single set $Z$ of size at most $n/F$ such that, except for fewer than $\lceil n/F\rceil$ surviving vertices $x$, the following task is impossible.

* Pick an independent set $P_x$ of at most $\lfloor C/F^3\rfloor$ vertices of $G$ outside $Z$. It can include deleted points. Forbid at most $\lfloor\sqrt l/2\rfloor$ points of $N_G(x)$ by taking out $N_G[P_x]$ from that neighbourhood.
* For every $B_i$ either $P_x$ meets $B_i$, or the remaining neighbourhood contains a blocker on $B_i$ at $x$. A blocker is a bare neighbour singleton or a pair completing a triangle with $x$ in $G$.

When $x\in B_i$ there is no such blocker, so the independent set has to hit that base. For instance a single $u\notin Z$ in all bases containing $x$ suffices if its closed neighbourhood misses $N_G(x)$ and $x$ has a blocker on every other base. The latter condition holds automatically for exact maxima. Section 4 gives the stronger obstruction in which the forbidden set may be substantially smaller.

## 2. Finite simultaneous installation

Take $N$ distinct centres $x\in V(H)$, each with a choice $P_x$ as above, using at most $h$ neighbourhood omissions. Write
$$
 A_x=N_G(x)-N_G[P_x],\qquad R_x=P_x\cup A_x .
$$
Use only centres meeting the blocker condition. At most $D$ rows $R_x$ may contain any one physical point. In applications $D\le 2C$. The maximum degree controls the neighbourhood part, while the added independent sets require separate accounting.

For each $i$ and each $x$ with $P_x\cap B_i=\varnothing$, let $\tau_i(x)$ be the minimum number of points hitting all its blockers in $A_x\cap B_i$. Put
$$
 U_i(t)=|\{x:P_x\cap B_i=\varnothing,\ \tau_i(x)\le t\}|.
$$
Take $m\ge k+1$ independent uniform centre draws with replacement. Set $p=(m-1)D/N$ and fix an integer $t\ge 2$. With $\bar s=N^{-1}\sum_x|P_x|$, the following expression bounds the probability of losing any particular position.
$$
 \delta=2C p^2+\bar s p+
  2p\sum_i\left(\frac{U_i(t)}N+(3/4)^{\lfloor t/2\rfloor}\right).
                                                                    \tag{3}
$$
The middle term pays for retaining every patch point. There is also a version that requires only one successful test per base.

**Allocation.** For each physical vertex independently, give it to one uniformly chosen position whose raw row contains it, if there is any. Include even points in the opening in this bookkeeping. Drop a position if any of its at most $2C$ points occurred at three or more positions, or if it lost a required test. Require all its patch points in the average-size version. For each base missed by the patch require at least one whole surviving blocker. The resulting rows are pairwise disjoint.

To verify (3), condition first on the centre of the tested position. The probability another position claims a specified point is at most $p$, and the probability that at least two do is at most $p^2$ by independence of the raw draws. This gives the first term and the average-size term. For a short test fix one blocker. Failure requires another claim on at least one of its two or fewer points. For a long test a maximal disjoint list of blockers has size at least $\lceil(t+1)/2\rceil$, since its union hits every blocker. Again the first blocker must be contested. Conditional on **all** raw draws, if no triple occurred on this row then each of the remaining disjoint blockers survives with probability at least $1/4$, independently across those blockers. This gives the last term. There is no independence assumption between bases.

Alternatively take the required tests on each base to be all singletons in $P_x\cap B_i$ **and** all available blockers on that base. Each retained position must win at least one of these tests per base. The same proof gives (3) with no average-size term, counting every centre whose combined family has hitting number at most $t$. This alternative does not automatically have a small short count.

If $m(1-\delta)>k$, retain $k+1$ successful positions. Put a triangle-free graph of independence at most $b$ on them by restricting a Ramsey extremizer. Join each to its allocated points still in $H$. The patch points are isolated in their row. The other points lie in one original neighbourhood with centre still in $H$. Thus no old bare edge of $H$ gains a tip, no four-clique arises, and every template edge is bare by row disjointness. Losing row points cannot change these conclusions.

Order is $n+1$, so there must be a safe excess. Its old part $T$ is intrinsically safe in $H$, and its $j$ new points satisfy $C-|T|<j\le b$. On each base every such point forces a different omission. A paid point deleted in the opening is already missing, a patch point or bare neighbour is isolated in the row, and a surviving pair makes a triangle with its site. Thus $|B_i-T|\ge j$. Extend $T$ to a maximal selection in $H$. All strict union inequalities persist. This proves (2).

## 3. Paying for short tests

First use empty patches outside the union. On each base the outsiders with no blocker have independence at most $a_i$ since an independent family of them joins the base simultaneously. By the elementary Ramsey recursion there are at most $\binom{a_i+3}3$ such outsiders. Over all bases this costs $O(C^{19/10}F)=o(n/F)$, so (1) leaves at least $n/F$ centres.

For arbitrary patches, every short test counted in $U_i(t)$ implies $x$ is outside $B_i$ and can join $B_i$ after at most $r=t+h$ omissions. Indeed remove the lost neighbourhood points and the hitting set. By [OmissionRecords §1](OmissionRecords.md#1-a-deletion-price-for-outsiders), uniformly in $r$,
$$
             U_i(t)\le 4C(a_i+512r^2 C^{1-1/r}).                   \tag{4}
$$
This is a count of centres, not of possible requests. It uses original witnesses in precisely the same graph as the row construction.

Take $m=2(k+1)$, $t=\lceil2\sqrt l\rceil$, $h\le\sqrt l/2$, $N\ge n/F$, $D\le2C$. Then $p=O(F^2 l/C)$ and $pq=O(F^3 l)$. Uniformly
$$
 \frac{U_i(t)}N=O\left(Fl(C^{-7/10}+l\exp(-(2/5-o(1))\sqrt l))\right).
$$
The long factor is at most $(4/3)\exp(-\log(4/3)\sqrt l)$. Both sums in (3) tend to zero since $4/16<2/5$ and $3/16<\log(4/3)$. Also $Cp^2=o(1)$. This proves the first result and permits patches of average size $o(C/(F^2 l))$.

## 4. The cost of the independent patches

To get a useful obstruction we restrict the patch size to $s=\lfloor C/F^3\rfloor$. Greedily accept distinct feasible centres with patches of size at most $s$, forbidding every point already used by $C$ patches. If $\lceil n/F\rceil$ centres are accepted, their row loads are at most $2C$ and $sp=o(1)$, contradicting failure of (2). Otherwise the saturated set $Z$ has order at most $ns/(CF)$, and every unaccepted centre fails even with only $Z$ forbidden. This proves the obstruction **for patches of size at most $s$**. More generally any positive integer $s=o(C/(F^2l))$ works with the same formula. For singleton patches the forbidden set has order at most $n/(CF)$.

## 5. What a covered centre must pay

There is a stronger alternative at the same parameters, including when the union is the entire graph. Assume (2) fails. For each surviving $x$ consider independent patches of the size and deletion budget in Section 4, but require the blocker condition **only for bases not containing $x$**. Call a base free at $x$ if it contains $x$ and misses $P_x$.

Let $\mathcal D_x(P_x)$ consist of distinct physical sets $D'$ for which there exist a free base $B$ and one intrinsically safe $T$ in $H$ with
$$
 x\in T,\qquad |T\cup B|=C,\qquad D'=B-T,\qquad
 |D'|=C-|T|<b.
$$
No maximality is imposed on $T$. Fix $s$ as in Section 4, $m=2(k+1)$ and put $p_*=2CmF/n$. There is a set $Z$ of at most $ns/(CF)$ points such that for all but fewer than $\lceil n/F\rceil$ surviving centres, **every** such patch avoiding $Z$ satisfies
$$
           \boxed{\qquad\sum_{D'\in\mathcal D_x(P_x)}
                          p_*^{|D'|}\ \ge\ 1/4 .\qquad}              \tag{5}
$$
Count the empty set once, even for many free bases. An empty patch qualifies except at $o(n/F)$ centres by the zero-blocker estimate in Section 3 (now applied separately on the outside of each base).

In particular, outside the stated exceptional set, if a surviving vertex lies in no intrinsic maximum and its empty patch qualifies, there must be at least $1/(4p_*)$ distinct nonempty omission sets for the empty patch. More generally if the deficit through that point is at least $r\ge1$, the count is at least $p_*^{-r}/4$. A stronger consequence of (5) is that **any set meeting every omission set has size at least $1/(4p_*)$** if we use the hitting version below. The same tests apply after masking any free bases that an allowed patch can hit.

**Proof, including the hitting version.** For each patch one may replace the left side of (5) by the minimum of
$$
                       \sum_E w_E p_*^{|E|}
$$
over nonnegative weights with $\sum_{E\subseteq D'} w_E\ge1$ for every $D'\in\mathcal D_x(P_x)$. In particular singleton lists test ordinary hitting sets. Greedily choose centres with patches violating this stronger bound, retaining a witnessing list at each, and imposing the same load limit as in Section 4. If the process stops early the saturated points give $Z$. Otherwise use $N=\lceil n/F\rceil$ chosen centres in the following draw.

Use Section 2 without requiring any payment at a free base. The short estimate (4) still applies because every tested base either meets the patch or excludes the centre. Besides the earlier reasons for dropping a position, drop it if

* another raw centre belongs to a base containing this centre,
* its centre occurs in another raw row, or
* the total weight of sets $E$ admitting an injection into other raw positions is at least one, where each point must occur in its assigned raw row.

The first two probabilities, averaged over the draws, are at most $(m-1)q(C/N)^2$ and $(m-1)2C/N$ respectively, both $o(1)$. For a fixed $E$, even conditional on the current centre, the last event costs at most $((m-1)2C/N)^{|E|}$ by summing over injections. Thus the expected weight of assignable sets is less than $1/4$, and Markov bounds the drop probability by the same number. All drops are evaluated on raw draws or on the initial allocation, without resampling. More than $k$ positions survive in some outcome.

Install as before. Take an excess with old part $T$ and $j$ sites. Since (2) fails, extending $T$ to a maximal selection gives a covering base $B$, so $|B-T|\le C-|T|<j$. At most one used position is free on $B$. It follows that exactly one is free, with centre $x$, and the integer costs satisfy
$$
                  |B-T|=C-|T|=j-1.
$$
All omissions are accounted for by the other positions, one each. None can pay $x$, so $x\in T$. Now $B-T$ belongs to the designated family at $x$. The actual distinct payments give injections for every subset of $B-T$, of total weight at least one, a contradiction. This proves the stronger version. It uses one actual selection and keeps the simultaneous assignment even if many bases describe that selection.

**Simultaneous probabilities.** Equivalently, for each of the asserted centre and patch choices there is a probability law on actual witness pairs $(B,T)$ defining the family, with
$$
               \Pr(E\subseteq B-T)\le 4p_*^{|E|}                  \tag{6}
$$
for **every** set $E$ of physical points. Indeed finite LP duality gives masses on the omission sets of total at least $1/4$, with mass on supersets of each $E$ at most $p_*^{|E|}$. Normalize and choose a witnessing pair for each set. Conversely (6) bounds the expectation of every fractional cover from above by four times its cost. The law can depend on the centre and patch. If an empty omission is available, a point mass there works and this conclusion alone gives no dispersion.

## 6. Two consequences for actual selections

**A dichotomy without any prescribed family.** In every such $H$ either there are more than $CF$ inclusion-maximal intrinsic selections of deficit below $b$, or **all but $O(n/F)$ surviving vertices lie in intrinsic selections of size exactly $C$**. In particular if the opening drops rank, the first alternative is compulsory.

Indeed take the full list of these maximal selections as bases if it is short enough. They are originally safe and $b\le k+1$ by disjoint edges. Apply the proof of (5) with empty patches outside the zero-blocker exceptions. When testing an excess, take as $B$ the actual extension of $T$ to a maximal selection. Then $T\subseteq B$, so the tightness proved there forces $|B|=C$ and $x\in B$. Equivalently the entire proof of (5) works with only witness pairs having $T\subseteq B$ in this application, since we are free to choose this covering base. Thus a centre outside all intrinsic maxima has cost zero for the restricted family. There are fewer than $\lceil n/F\rceil$ such nonexceptional centres. This argument neither prescribes the union of the bases nor assumes a rank drop.

**Only one omission per entrant.** For a general family covering every maximal selection of deficit below $b$, use the empty patch. For all but $O(n/F)$ centres there is a law as in (6), with constant eight in place of four, supported on pairs for which

* $B$ itself survives in $H$ and is intrinsically safe there,
* each $y\in T-B$ can join $B$ in $H$ after omitting at most one point of $B-T$.

To prove this, exclude centres belonging to more than $C^{1/10}$ bases. Their number is at most $qC^{9/10}=o(n/F)$. For each incident base with a deleted point, designate one. For each surviving but intrinsically unsafe base designate a newly bare pair (there are no new triangles). Choosing that base requires an omission among these designated points. By (6) the total probability is $O(C^{1/10}p_*)=o(1)$.

Fix a remaining incident base. For an entrant $y$, the actual omissions $B-T$ meet every blocker on $B$ in $H$. If no single actual omission suffices and some two do, $y$ belongs to a list of size $O(C^{3/2})$ by [OmissionRecords](OmissionRecords.md) in $H$ at $t=2$. Each such $y$ has at most four minimal two-point requests by branching on an unhit blocker. If even two actual omissions do not suffice, the same tree through three steps has at most eight paths of length three and some path lies in $B-T$. Use all $n$ possible entrants for this case. Thus the total excluded probability over all incident bases is
$$
         O\big(C^{1/10}(C^{3/2}p_*^2+n p_*^3)\big)=o(1).
$$
Conditioning on the good event costs at most a factor two. **Simultaneous return.** Suppose in addition that each base surviving intrinsically is either inclusion-maximal in $H$ or has deficit at most $C^{1/8}$. Then the one-point tests can be made simultaneous. We can require
$$
            T=(B-P)\cup A,\qquad |A|=a_i,\qquad
            P=\bigcup_{y\in A}P_y,\quad |P_y|\le1,                 \tag{7}
$$
where $(B-P_y)\cup\{y\}$ is safe in $H$. Here $B=B_i$, $A=T-B$, and the joint law still satisfies (6) with constant eight. In particular the output deficit is at most the base deficit. If $B$ is a maximum in $H$, all $a_i$ payments must be distinct singletons and the exchange preserves maximum size.

For the proof use the original law before conditioning, and restrict to centres belonging to at most $C^{1/20}$ bases instead, still losing $o(n/F)$ centres. On an otherwise good outcome choose empty payments when possible and otherwise choose an actual singleton payment in $B-T$ for each entrant. There are $O(a_i^3)$ possible empty-payment entrants for $a_i>0$ by the same independence bound as before, none at a maximal base. There are $O(C(a_i+1))$ nonempty-payment choices including the specified point, by OmissionRecords at one and branching on a first blocker. At any fixed payment point $u$ the corresponding entrants are neighbours of $u$. They induce a triangle-free graph with independence at most $a_i+1$, since any independent group can join $B-u$. Thus at most $O((a_i+1)^2)$ choices use any one payment.

The only trouble on restoring $B-T$ outside the chosen payments is a triangle through two entrants and a restored point. For each possible pair of entrants with their payments, if there is a common neighbour in $B$ outside their two payments, designate **one** in advance. If the pair occurs in the original $T$, that point must be omitted, even if it happens to be paid by a third entrant. With $v=a_i+1$, the following bounds count potential records per base and the number of distinct points they require omitted.

| Payments | Records | Required omissions |
|---|---:|---:|
| Two distinct nonempty | $O(C^2v^2)$ | 3 |
| Same nonempty | $O(Cv^3)$ | 2 |
| One empty | $O(Cv^4)$ | 2 |
| Both empty | $O(v^6)$ | 1 |

Multiply each count by four times $p_*$ to the indicated power and sum over at most $C^{1/20}$ bases. This is $o(1)$ since $p_*=C^{-1+o(1)}$, $a_i\le C^{3/10}$ and the last two rows occur only for $a_i\le C^{1/8}$. Thus we may condition once on avoiding all the exceptional events with probability at least $1/2$. Restore the unused omissions. No triangle with two entrants is introduced by the argument above. One-entrant conflicts are excluded by the individual tests, and internal conflicts by safety of the two parts. Tightness gives $|A|=a_i$ and the restored set still contains $x$. Its omission set only shrank, preserving the probability bound and the depth restriction. This proves (7).

In fact every subfamily $A'\subseteq A$ can return with just its own payments. Any common neighbour in $B$ of two chosen entrants lies in the union of those two payments after the exceptional pairs were excluded. Thus a maximum base gives $2^{a_i}$ distinct intrinsic maxima, all through $x$, from one assignment. This assertion concerns the conditioned pairs, not arbitrary maximum exchanges.

## 7. Excluding even a cover after a rank drop

**Theorem.** Under the opening and order hypotheses of Section 1, suppose at most $CF$ originally safe bases of deficits below $b$ cover all inclusion-maximal intrinsic selections of deficit below $b$. Then all but $O(n/F)$ surviving vertices lie in intrinsic selections of size $C$. In particular if the opening drops rank, **no such cover exists**. Equivalently (2) then holds at arbitrary overlap and even at full union. No maximality or survival hypothesis on the bases is needed.

The rank-drop statement is nonvacuous as a depth test because $n-k>M(C-b)$ by disjoint union and $M(b)>k$. Smaller-cap comparison gives some selection of deficit below $b$. The result strengthens the first dichotomy of Section 6 from a count to a covering number.

For the proof take a vertex $x$ with the conclusion (7) but in no intrinsic selection of size $C$. The deficit hypothesis for (7) holds since $b\le k+1=C^{o(1)}$ or smaller. We will obtain one fixed base admitting at least $C^{1/3-o(1)}$ mutually compatible single swaps. This constructs at least
$$
                         2^{C^{1/3-o(1)}}
$$
distinct intrinsic selections of its size. The list is a cover by the union test, not necessarily the full list of maximal selections.

All but $n/F$ vertices occur in at most $R=\lceil qCF/n\rceil$ bases by incidence counting. Restrict $x$ to these vertices as well. Under the law in (7), some fixed base $B$ has probability at least $1/R$. Condition on it. Each point of $B$ is paid with probability at most $8Rp_*$, and there is at least one payment since the restored selection contains $x$ and therefore still has positive deficit. We used empty payments whenever individually possible. Hence at least $1/(8Rp_*)=C^{1-o(1)}$ different points of this one base support a swap, none of them $x$.

For each such point choose an entrant actually paying it in its corresponding exchange. Any chosen entrant can be used at most twice, since it has a blocker on $B$ in $H$ and its payment must lie in that blocker. Keep one swap for each distinct entrant. The entrants induce a four-clique-free graph, so the elementary Ramsey recursion gives an independent subfamily of order $C^{1/3-o(1)}$. Any subset of its swaps is legal. The individual payments clear all one-entrant conflicts, and no conflict can contain two independent entrants. The removed points are distinct, so every result has size $|B|$ and contains $x$. This last combination works across different witness pairs precisely because the base and all intrinsic supports are the same and we selected independent entrants.

Now every one of these results extends to a maximal selection still of deficit below $b$, so each result $U$ must have $|U\cup B_i|\le C$ for some listed base. Then $|U-B_i|<b$ and $|B_i-U|<b$. A fixed base covers at most $(\sum_{j<b}\binom nj)^2$ such sets. Multiplying by $CF$ gives only $\exp(C^{o(1)})$ since $b\le k+1$. This contradicts the number of choices of swaps.

## 8. Why full union can still be easy

Take arbitrarily many disjoint pairs of triangles. A base omits one point per triangle, with the two omissions at corresponding positions in each paired block. The resulting exponentially many bases are maxima covering every vertex. For centre $x$ use its corresponding point in the paired triangle as a single patch. No contact is lost. When the base contains $x$ it contains the patch, and otherwise it contains the opposite pair at $x$. Rows have load three. This family also admits a direct installation by choosing one centre per paired block. A selection that omits different positions in a paired block gives a maximum escaping all the prescribed maxima. This control is below Ramsey order.

[Checks](contested_rows.py) exercise the physical allocation, the injection argument, actual forbidden cliques and the obstruction to simultaneous restoration. This does not force a cheap rank drop or a short cover. With a short cover at the indicated depth the surviving case has size-$C$ selections through almost every vertex and resistance to the independent patches above. No universal comparison follows.
