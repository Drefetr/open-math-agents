# Forcing link edges inside individual selections

[ThreeBankPrice](ThreeBankPrice.md) forces a link edge on the union of two comparison banks. That edge might cross between them. Here three comparison banks force an edge **inside one bank**, up to an error linear in deficits and payment. The crucial obstruction is a four-clique on one owner and three compulsory contacts. We also prove a simultaneous version with private witnesses across all owners.

## 1. Finite statement

In one four-clique-free graph of safe rank $C$, safety excludes original bare edges and triangles. Write $d_F=C-|F|$ and $c_E(Y)$ for the fewest omissions from $E$ to admit a disjoint safe $Y$. Use any $H\ge0$ satisfying
$$
                   c_E(Y)\le |Y|+d_V+d_E+H                         \tag{1}
$$
for every disjoint safe $V,E$ and $Y\subseteq V$. One can take the nonnegative maximum net payment.

Take pairwise disjoint safe $S,W_1,W_2,W_3$. For $P\subseteq S$ assume no $s\in P$ has an edge of its link inside any single $W_i$. There may be arbitrarily many triangles $sxy$ with $x,y$ in different banks. Set $D=d_S+\sum_i d_{W_i}+H$. Then
$$
                         |P|\le K D,\qquad K=348.                   \tag{2}
$$
The constant is a convenient bound. In particular for $r$ disjoint comparison banks of deficit at most $d$, all but $K\binom r3(d_S+3d+H)$ owners have an internal witness in all but at most two banks.

## 2. Assigning centres simultaneously

Clean $P$ against each bank successively, retaining the final common set $Q$. For each point $w$ of a bank its blockers on the remaining owners are bare singletons and pairs completing triangles with $w$. While some family has no common point and is nonempty, delete two disjoint blockers from the owners. These exist because pair blockers form a triangle-free graph in the link. After $l$ steps on one bank the at most $l$ points used there cost at least $2l$ omissions on $S$, so $l\le D$ by (1). Later restrictions preserve the common-point property. Thus $|P-Q|\le12D$.

Fix centres on $Q$ for all nonempty families. A family is either a bare singleton or a star of pairs about the chosen centre. For $J\subseteq Q$ let $W_J$ denote the points of bank $W$ whose family has a blocker contained in $J$. Since no triangle has one owner and two points of this bank,
$$
                   |J|-d_W\le |W_J|=c_W(J)\le |J|+d_S+d_W+H.      \tag{3}
$$
The following losses are per bank.

* At most $d_W$ owners are not chosen as centres. They can all join $W$.
* At most $2D$ owners are chosen by more than one point. The excess over distinct centres is at most $|W_Q|-(|Q|-d_W)\le 2D$.
* At most $12D$ points have a star with just one or two leaves. Take $J$ by independent fair coins. A bare singleton activates with probability $1/2$, and a star with $l$ leaves with probability $(1-2^{-l})/2$. Each short star loses at least $1/8$ from the baseline $1/2$. By (3) the total loss $|W_Q|/2-\mathbb E|W_J|$ is at most $(d_S+d_W+H)/2+d_W\le 3D/2$.

Outside at most $45D$ more owners across all three banks, every $s$ therefore has a unique representative $w_i(s)$ choosing it in each bank. This point is adjacent to $s$ and has either a bare singleton or at least three leaves. Keep the centres and the coin space on the original $Q$, including the exceptional owners. Only the list of owners for which we request representatives has shrunk.

## 3. Missing internal edges force contacts between banks

Fix two banks $W,R$, with representatives denoted $w(s),x(s)$. The inequality
$$
                       c_{W-W_J}(R_J)\le3D                          \tag{4}
$$
from [ThreeBankPrice, Section 2](ThreeBankPrice.md#2-the-mixed-conflicts-that-survive-a-partial-return) still holds. Indeed $(W-W_J)\cup J$ is safe with deficit at most $2d_W+d_S+H$. Admitting $R_J$ to it costs at least $|J|-d_R$ on $J$ alone, since any retained owners compatible with $R_J$ can take back all of $R-R_J$. Apply (1) with $V=R$ and use (3). This uses the two internal absences separately. It makes no claim about triangles crossing $W,R$.

Let $X$ consist of the representatives $x(s)$ for which $x(s)w(s)$ is **absent** among the owners retained in Section 2. Take a maximal list of forbidden cliques $A\cup B$ in $W\cup X$ with disjoint $W$-parts $A$, where $B\subseteq X$. Both parts are nonempty. Their $W$-parts together cover the conflicts, so
$$
                  a=\sum |A|\ \ge c_W(X)\ge |X|-d_W .
$$

Take fair independent coins on $Q$. For a given list member, require exclusion of the centres of the points of $A$ with nonempty families. For each $x(s)\in B$ require inclusion of $s$. This cannot collide with an exclusion. Only $w(s)$ in $W$ chose $s$, and that point misses $x(s)$ whereas every point of $A$ sees it. If $x(s)$ has a star, require also one of its leaves chosen in advance outside the at most two excluded centres. This is why three leaves suffice. Thus $B\subseteq R_J$ and $A\subseteq W-W_J$ with probability at least $|A|/32$ (at most five fixed coins for $|A|=1$, four for $|A|=2$). Every surviving clique costs a separate omission on $W-W_J$. By (4),
$$
                       a/32\le3D,\qquad |X|\le97D.
$$

Representatives in a bank are distinct for distinct owners. Therefore at most $97D$ retained owners miss the contact for this bank pair. Outside the three exceptional lists the owner and its three representatives would span a four-clique. This proves (2) since $12+45+3\cdot97=348$. A bare representative already precludes a contact to a second representative of the same owner.

## 4. Private internal edges from a bounded number of banks

Here is a disjoint version with deliberately loose constants. Take $3r$ pairwise disjoint safe comparison banks outside $S$, of deficits at most $d$, grouped into $r=64K$ triples. Put $D_*=d_S+3d+H$. Except for at most $2KD_*$ owners we can assign each $s\in S$ a link edge **inside one of the banks**, disjoint across all assigned owners.

For $P\subseteq S$ let the options be all such edges of its members. A vertex cover of the options on any one triple has size at least $|P|/K-D_*$ by (2) applied after deleting that cover. Thus the cover number across all banks is at least
$$
                           r(|P|/K-D_*).                            \tag{5}
$$

First give each owner a distribution over its options and a private rejection symbol. We claim these can be chosen with expected load at most $2K/r=1/32$ at each bank point and expected total rejections at most $KD_*$. To see this, charge prices $p_v\ge0$ for bank points and $z\ge0$ per rejection. The cheapest cost $b_s$ is the minimum of $z$ and the edge costs $p_u+p_v$ for that owner. For $0<t\le z$, all options for owners with $b_s\ge t$ are covered by the points of price at least $t/2$. By (5) and integration,
$$
      \sum_s b_s\le KD_*z+(2K/r)\sum_v p_v.
$$
This proves feasibility by separation. Explicitly the compact convex set of attainable load vectors, counting rejection as one additional coordinate, must meet the box of coordinatewise upper bounds. Otherwise take a nearest attainable point to the downward box. Its positive excesses give nonnegative prices with strictly larger minimum cost than the priced bounds, by differentiating squared distance along every segment from that point. The minimum cost separates over owners, contradicting the displayed inequality.

Drop owners with rejection probability at least $1/2$, losing at most $2KD_*$. Condition each remaining distribution on acceptance, so loads are at most $1/16$. Choose independently. Use one bad event for each pair of owners choosing a particular pair of intersecting options. For each owner the sum of probabilities of events involving it is at most $2/16$, by conditioning on its own edge and summing the loads at its endpoints. Thus for an event $E$ the sum of probabilities of other events sharing either variable is at most $1/4$.

For completeness the probability of $E$ conditional on avoiding any list of other events is at most $2\Pr(E)$. Induct on list size, separating the non-neighbours of $E$ first. Avoiding these leaves its probability unchanged by independence. Conditional on avoiding them, the remaining neighbours have total probability at most $1/2$ by the induction hypothesis if any remain. Division proves the bound. All conditioning probabilities are positive by the same induction since each individual probability is at most $1/8$. Successive avoidance now gives a disjoint choice.

## 5. At Ramsey order

Let $n>M(C)$ at the least failing cap and $S$ be a maximum. Suppose $H=o(C)$. In any exterior missing $o(C^2/\log C)$ points of the graph, take successive disjoint intrinsic maxima, each originally safe. For any fixed $0<\eta<1$, there is a constant $c_\eta>0$ such that all but at most $\eta C$ owners can simultaneously receive at least $c_\eta C/\log C$ disjoint link edges **in distinct individual banks**. All assigned edges are disjoint even between owners.

Indeed put $a=\eta/(24K)$. Up to $b=\lfloor c C/\log C\rfloor$ successive banks have deficits at most $aC$ for sufficiently small fixed $c>0$. Otherwise some positive deficit $d'>aC$ after $l$ deletions gives $l>M(d')$ by smaller-cap comparison and disjoint union, impossible since $l\le o(C^2/\log C)+bC$ and $M(\lfloor aC\rfloor)=\Omega_a(C^2/\log C)$ by [Ramsey growth](RankLoss.md). Use full groups of $3r$ banks. For large $C$ each group misses at most $2K(3aC+H)\le\eta C/2$ owners by Section 4. Thus at most $\eta C$ owners miss more than half the groups. The other owners have the claimed private edges in different banks, one per successful group. The reservations use a positive fraction of the order since $n\le M(C-1)+C+1$ by deleting a closed neighbourhood.

Under $H\le C^{1-\epsilon}$ one can start inside the synchronized exterior of [ArbitraryOwners](ArbitraryOwners.md#4-synchronizing-then-reserving). Allow half the exception budget for its discarded owners. Every assigned edge for a remaining owner then has one endpoint on each prescribed shore, with the same adjacency vectors to the early partners across all these different later banks. The earlier load-five partner assignment remains available outside this exterior.

## 6. Turning the reservations into simultaneous exchanges

At the least failing cap, suppose $H\le C^{1-\epsilon}$ with fixed $0<\epsilon<1/2$. A further consequence is a family of safe selections obtained from **one** safe $F$ by arbitrary subsets of $l$ exchanges $t_i\mapsto s_i$, where the $t_i$ are distinct in $F$ and the $s_i$ are distinct in the prescribed maximum $S$ disjoint from $F$. All $s_it_i$ are edges. We can achieve
$$
       l=\Omega(C^{1-\epsilon/5}),\qquad
       \frac{l}{1+d_F+H}=\Omega(C^{\epsilon/5}).                     \tag{6}
$$
In particular all $2^l$ selections have the same near-maximum size. More precisely, for any threshold $C^{1-\epsilon/5}\le L=o(C)$ we get either
$$
  l\ge L,\quad d_F=O(C^{1-\epsilon}),
  \qquad\text{or}\qquad
  l=\Omega(C),\quad d_F=O(L).
$$
Use $L=C^{1-\epsilon/5}$ for (6).

**Start in one bank.** Take just the fixed $3r$ banks of Section 4 as successive intrinsic maxima after $S$, and one extra disjoint bank $R$ for comparison. Their deficits are $O(\sqrt{C\log C})=O(C^{1-\epsilon})$. Section 4 puts $\Omega(C)$ disjoint witness pairs $t_i,u_i$ into one bank $W$, with triangles $s_it_iu_i$ for distinct owners. Use [ExchangePrices, Section 1](ExchangePrices.md#1-finite-statement) in both directions between $S,W$ with $R$ and with $q=1,A=\lceil C^{\epsilon/2}\rceil$. The bank exclusions and cleaning losses cost $O(C^{1-\epsilon/2})$ points. Discard all indices touching these losses in either direction. There are still $\Omega(C)$ indices. The reverse direction (source $W$, target $S$) gives singleton equality on an exterior $U$ missing $O(C^{2-\epsilon/2})$ points, including all three banks in the loss. This follows from its exclusions, the degree bound and discarding points with more than $A$ contacts.

**Two tips or a single pair.** On the forward cleaned target $W^*$, consider the chosen pairs. Greedily pack disjoint forward records using the chosen pair and any second pair blocker of the same owner, avoiding the forward exclusions. These pairs share the nominated centre. If there are at least $L$ records, their centre substitutions on $W^*$ work for all sublists by ExchangePrices. This is the first outcome.

Otherwise remove the packed triples of bank points and the forward bank exclusions from $W^*$, obtaining $W_0$ of deficit $O(L+C^{1-\epsilon/2})=O(L)$. Discard indices whose pairs were removed. Each remaining owner now has exactly one blocker on $W_0$, its chosen pair, by maximality and the common-centre property.

**Removing extra conflicts.** Call $i,j$ obstructed if some $w\in W_0$ outside both their pairs makes a triangle with $s_i,s_j$. Maximally pack such obstructions disjoint including the two pairs and the extra point. For $p$ obstructions, inserting the $2p$ owners costs at least $3p$ on $W_0$. Each pair loses a point and the extra point must also go. By (1) with $V=S$, $p\le d_{W_0}+H$. Remove their reserved bank points, dropping indices hit. On the remaining bank $W_1$ we have $d_{W_1}=O(L)$ and still $\Omega(C)$ indices. Any triangle with two remaining owners and a bank point now uses a point of one of their own pairs.

For each index inspect each of its two endpoints. Count the other remaining owners forming a triangle with this endpoint and its own owner. If a linear number of indices have an endpoint with count at most one, designate such an endpoint to be kept. On this class draw an arrow to its possible other owner if also in the class. Outdegree at most one gives an independent subfamily of at least a third by the average-degree bound. For this subfamily replace the **other** endpoint by the owner on $W_1$. All subsets work. Each inserted owner loses its only blocker, and any conflict between two inserted owners would require a kept endpoint and an arrow. This proves the second outcome in this case.

**Two competing substitutes.** Otherwise take the class $D$ of owners for which both endpoints have count at least two. One of the two classes has at least half the remaining indices, so in this branch we can take $|D|=\Omega(C)$. For each $s_i\in D$, either endpoint individually supplies a reverse record with target $s_i$ and two other owners as tips. All these points avoided the reverse exclusions. We do not require the records to coexist in a single exchange.

For $x\in U$ no minimum omission set admitting $x$ on the reverse cleaned bank $S^*$ contains $s_i$. Indeed if it did, one of $t_i,u_i$ misses $x$ by four-clique-freeness. Replace $s_i$ by that endpoint. The same omissions minus $s_i$ admit $x$ at lower cost, contrary to the singleton equality. Consequently **no edge inside $D$ has a tip in $U$**, since such a blocker would have to be hit by a minimum omission set.

Take a fresh intrinsic maximum $W'$ in $U$. Its deficit is $O(C^{1-\epsilon/4}\sqrt{\log C})=O(L)$. Apply the free substitutions of [BankCompletion, Section 2](BankCompletion.md#2-free-substitutions-on-the-uncovered-part) to $D$ and $W'$. Explicitly clean $W'$ against $D$ by deleting two disjoint blockers whenever possible, at cost $O(L)$ by (1). Drop all chosen centres of the remaining nonempty blocker families. All of $D$ can then enter together because no two of its members make a triangle with a bank point. The cap forces at least $|D|-O(L)$ distinct centres. One owner per centre gives the desired simultaneous exchanges on the cleaned bank. This completes (6).

## 7. Scope

The new restriction concerns where each link edge sits. Selecting its two endpoints inside a single safe bank retains that bank's exchange constraints and lets the other banks remain untouched. We have not proved that these constraints conflict with the synchronized patterns, or converted a large value of $H$ to an order gain.

[Checks](internal_witnesses.py) exercise the activation loss, the missing-contact exposure, the four-clique obstruction and the disjoint rounding estimates.
