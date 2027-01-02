# Keeping the sources in a matching recovery

The order bill in [FarSchedules §3](FarSchedules.md) can lose the **entire source term**. This works for any compatible action family covering the physical points, regardless of list sizes and conflict degrees. With no preliminary deletion and all targets used, even one such action is impossible at maximum order. After deletions there is an exact price on singletons and pairs of deleted vertices. It includes actual triangle witnesses for edges that are absent during the recovery.

## 1. A source need not be deleted

Take a four-clique-free graph $G$ of order $n=L(C)$, maximum at safe cap $C$. Safety excludes triangles and bare edges (edges without a common neighbour). As in [PhysicalHall](PhysicalHall.md), partition into sources $P$ of size $m\ge1$, independent targets $Q$ of size $s$, preliminary deletion $Y$, and remainder $R$. Assume $P\cup Q$ safe. Let $U\subseteq R$ include all common neighbours in $R$ of a source and another opened pivot in $P\cup Q$. Write $B_j=N_G(j)\cap R$.

Use a set of actions $E\subseteq U\times Q$ with $d_{G[R]}(v,B_j)\ge3$ for each $(v,j)\in E$, counting distance to the empty set as infinite. Let $J$ be the used targets. Require only

* $B_j\cap U=\varnothing$ for $j\in J$,
* for actions $(v,j),(w,l)$ with $j\ne l$ and $vw$ an edge, $B_j\cap B_l=\varnothing$.

Both conditions hold for an independent action family in PhysicalHall covering $U$. The first follows by applying its first conflict rule to any action at a hypothetical point of $B_j\cap U$, using distance to exclude assignment to $j$ itself. No same-point rule is needed here.

Let $Z$ consist of the unused targets $l$ for which some $(v,j)\in E$ has $v\in B_l$ and $B_j\cap B_l\ne\varnothing$. Put $D=Y\cup Z$. Write $\nu(E)$ for bipartite matching number. Then
$$
                       \boxed{\nu(E)\le |D|.}                       \tag{1}
$$

**Proof.** Every original edge $pj$ with $p\in P,j\in J$ was marked by safety. All its tips lie in $Y$. A tip in $P\cup Q$ violates safety, and a tip in $R$ belongs to $B_j\cap U$. In $G-D$ erase all these edges, keeping **every** source. Call the result $H$. Every safe set of $H$ was safe in $G$. No originally bare edge was erased and none of the erased edges belonged to a surviving triangle. This comparison is directly to $G$, since erasing a newly bare edge can increase rank relative to $G-D$.

For $(v,j)\in E$ a path in $H$ from $v$ to $j$ of length at most three must end through $b\in B_j$. If its interiors lie in $R$ it violates eligibility. A penultimate interior before $b$ cannot be a source, since then $b\in B_j\cap U$. A target there would lie in $Z$. Thus the distance is at least four.

In any matching of actions the matched targets have no edge to any matched endpoint. Their surviving neighbourhoods at adjacent matched points are disjoint by the second condition. Both obstructions of [FarSchedules §1](FarSchedules.md) are absent. Gluing the matching gains its size at unchanged cap, proving (1).

For the expansion $|E(W)|\ge\min(m,|W|)$ of PhysicalHall, where $E(W)$ is the set of targets reached from $W$, any $\min(m,|U|)$ points can be matched by Hall's theorem. Consequently
$$
            \min(m,|U|)+|J|\le |Y|+s.                              \tag{2}
$$
In particular when $|U|\ge m$ and $|Y|+s<2m$ the expansion itself is impossible. At $|Y|+s=2m$ and $|U|\ge m$ it requires $|J|=m$ and every unused target must be in $Z$.

**List consequence.** With $a$ or more options per point, let $D_0$ count maximum conflict degree on cells in different rows and different columns as in FarSchedules. If $D_0<a-1$, every listed target avoids $U$. Otherwise a cell listing $j$ would conflict with all options at a point in $B_j\cap U$, a different row with no option $j$. Take a conflict-free injection on $t=\min(|U|,a-\max(0,4D_0-1))$ rows when positive by FarSchedules §2. Even the unused listed columns avoid $U$, so
$$
                        t\le |Y|+s-a .                             \tag{3}
$$
For full lists, at least two targets and $|U|\ge s$, the sharper bound $s\le |Y|+\max(0,4D_0-1)$ holds even without $D_0<a-1$, since eligibility alone excludes every target contact with $U$.

## 2. The exact cost of retaining part of the deletion

Fix any matching $F\subseteq E$. For $X\subseteq D$ retain $G-X$ except that a source edge to $J$ is erased precisely when all its tips were deleted. The original cap comparison still holds. Call this graph $H_X$. In particular $H_D=H$ and $H_\varnothing=G$.

Build records in $G$ as follows.

1. For each matched pair take all paths of length two or three joining its ends.
2. For two matched points adjacent in $G$ take every two-step path between their matched targets.

For each path record its interiors in $D$. For every traversed source edge to $J$ include one of its actual tips in $Y$, using all possible choices in separate records. Every record is nonempty since $H_D$ passes both tests. **Each has size at most two.** For the first list a traversed source edge to $J$ can only be the final step. Indeed $v$ sees no used target, and a path $v,p,l,j$ with $l\in J$ would require adjacent targets. The source interior is outside $D$, leaving room for the tip. In the second list a source interior needs two tips and any other interior needs none. Repeated physical points count once.

A path survives in $H_X$ exactly when some corresponding record misses $X$. Matched points keep all their mutual adjacencies and matched targets still see no matched endpoint, so there is no alternating six-cycle or other crossed obstruction. Thus the transversal number $\tau_F$ is exactly the minimum cost in this restoration rule enabling the whole schedule. In particular
$$
                      |F|\le\tau_F\le |D|.                          \tag{4}
$$
This is not a claim of optimality among arbitrary graph changes.

Put $b=|D|-|F|$. On points without a singleton record, the graph of pair records has independence number at most $b$, by complementing a cover. At equality $b=0$ **every deleted point has its own singleton witness**. More generally at least $\lceil |F|/2\rceil$ disjoint records exist by maximal packing. There is also a simultaneous assignment of distinct physical points to all matched actions. Choose one point per record arbitrarily and give it as an option to each action involved in that record. For every submatching the points of its own records form a cover of size at least the submatching size by (4), with $J,D$ kept fixed. Apply Hall. This last assignment need not use disjoint whole paths.

## 3. Keeping the credit through a partial rank drop

Now assume $C$ is the least failure, so the maximum order at smaller cap $c$ equals the triangle-free order $M(c)$ at independence at most $c$. Require $U$ also to meet each originally bare source neighbour singleton in $R$ and each edge of each source link there. Pick any $A\subseteq P$ of size $r\ge1$. Take $W\subseteq U$ meeting those blockers for $A$ and containing every common neighbour in $R$ of an $A$ point and another opened pivot. In $H-A-W$ every safe selection can add $A$ in $G$. Indeed it was originally safe and the chosen points hit all possible new conflicts, including ones with another retained pivot. Thus its cap is at most $C-r$. All matching tests on $U-W$ persist under vertex deletion. Consequently
$$
        \boxed{|D|+r+|W|-\nu(E|_{U-W})\ \ge\ n-M(C-r).}            \tag{5}
$$
Under expansion one may replace the matching term by $\min(m,|U-W|)$. For the intended funded regime $m+s+|Y|<n-M(C-m)$, already $|U|>s$ by deleting $P,Y,U$ and returning $P$ with the targets retained. Equations (1) and (5) apply to one opening for every choice of returned sources. No extremality is transferred to the intermediate graph.

### One joint cover with no preliminary lists

In fact we can choose the entire deletion at once. Drop $U,R,Y,Q$ and eligibility from the input. Fix only the following in $G$.

* Sources $P$ and independent targets $J$ with $P\cup J$ safe.
* A matching $F$ from points outside $P\cup J$ to $J$ with **no** edges from the matched points to any target.
* Returned sources $A\subseteq P$, possibly empty.

Protect $P\cup J$ and all matched endpoints. The ground set is **every other vertex**. Use these records.

* Project onto the ground set every original forbidden clique meeting $A$.
* Use the two path lists of §2 in $G-A$. Record all ground-set interiors, and for each traversed edge from $P-A$ to $J$ include one original tip. Keep all tip choices.

Every such tip is outside $P\cup J$ by safety and outside the matched points by anticompleteness to $J$. Hence the same size-two bound holds, including when a path passes through protected vertices. An empty record means infinite cost.

Let $\tau$ be the common transversal number. Write $B_0=0$ and $B_r=n-M(C-r)$ for $r>0$. Then
$$
                        \boxed{\tau+r\ge B_r+|F|.}                   \tag{6}
$$
Indeed delete $A$ and a transversal. Erase the edges from the remaining sources to $J$ with no surviving tip. Every safe selection is originally safe and takes back all of $A$ by the first list. The second list is exact for the matching test by §2. Gluing gains $|F|$ at cap $C-r$. For $r=0$ this needs only maximum order. For $r>0$ it needs only smaller-cap comparison. The price is exact for erasing those contacts, hitting all return conflicts and passing the metric test. A less restrictive return policy might cost less.

Thus even without a proposed deletion the test reduces to vertex cover with forced singletons. For example any fractional cover of cost less than $(B_r+|F|-r)/2$ suffices by taking all points of weight at least one half. Equation (5) follows also by using $D\cup W$ as a candidate cover for a matching on the remaining points, taking only the matched targets as $J$.

## 4. Arbitrary pairs at the cost of larger records

There is a version of (6) requiring only a safe $A$ and an arbitrary matching $F$ of potential pairs outside it. Protect $A$ and the matched endpoints, and take all other points as the ground set. Keep the first list of §3. On the vertices outside $A$ use **only the original forbidden cliques disjoint from $A$**. Join two vertices if such a clique contains both. Each adjacency has a witness, either an original bare edge or an original triangle. For any further deletion keep precisely the adjacencies with a surviving witness.

This graph realizes original safety exactly on the remaining vertices. It is the induced remainder with all originally marked edges that became bare removed. Every original triangle still on those vertices keeps all three sides, and the retained original bare edges stay bare. It is the least edge subgraph retaining those original bare edges and triangles intact.

Record the following in the pre-deletion graph just described, choosing one witnessing clique for every step. Project the union of the chosen cliques onto the ground set, retaining all choices.

* Every path of length one through three within a proposed pair.
* Between two pairs, two paths matching their endpoints across, each of positive length, of total length at most three.
* The three adjacency steps of an alternating six-cycle of §1 in [FarSchedules](FarSchedules.md).

A record has size at most five. At most two internal vertices and three additional tips occur in the first type, one internal vertex and three tips in the second, and three tips in the last. Path intersections and coincident witnesses are charged once. Every surviving obstruction has a simultaneous choice of witnesses, and an unhit record preserves the corresponding obstruction. The matching theorem therefore gives (6) with this transversal number. The price is exact for the specified return-cover policy and the graph realizing original safety. An empty record again rules out that proposal. Neither a prescribed neighbourhood partition nor an initial distance assumption is required. This tests the actual supporting cliques even on steps between two protected endpoints.

## 5. Controls

For $m$ disjoint triples $v_i,p_i,j_i$ put edges $v_ip_i,p_ij_i$ and one shared point $y$ seeing all $p_i,j_i$. Use $Y=\{y\}$, sources $p_i$, targets $j_i$, and actions $(v_i,j_i)$. One may attach a private leaf to every target to make its row nonempty. All $m$ pairs still have distance two after deleting $y$ alone. Erasing the newly bare source edges makes every gluing legal. This gains $m-1$ net points, whereas charging for deleting all sources as well leaves a negative balance. This family is below maximum order for $m>1$.

A two-point record can be necessary. Take sources $p,q$, target $j$, $U=\{v\}$ and edges $vq,vw,wp,pj,py,jy$ with $Y=\{w,y\}$. Use action $(v,j)$. The only short path is $vwpj$. Its record is $\{w,y\}$ because $pj$ requires tip $y$. Either deletion works, although $y$ is outside the path. The [checks](retained_sources.py) compare the record criterion to actual distances after restoration. The outstanding case involves expensive surviving records, or openings whose eligible actions do not cover the required points.
