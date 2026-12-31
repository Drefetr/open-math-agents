# Distinct extra entrants and the cost of reusing them

**Result.** Work in a four-clique-free graph of order $n$ and safe rank $C>1$. A safe set avoids bare edges and triangles. Prescribe any $m\ge1$ maximum safe sets. There is one independent family $I$ outside them with
$$
 |I|\ \ge\ \frac{n-3mC}{(8m+1)(C-1)}.                               \tag{1}
$$
For **every** maximum $S$ and every prescribed maximum $T$, put
$$
             B=S\cap I,\qquad E=S-(T\cup I).
$$
Then $|E|\ge |B|$. There are vertex-disjoint paths $i,t_i,y_i$ for all $i\in B$, with $t_i\in T-S$ and $y_i\in E$. The second edges can be taken from actual conflicts avoiding **all** labels in $I$. Section 3 bounds reuse of the extras even across different choices of $S$.

The [strict exchange theorem](StrictRequests.md) gives a larger family with one extra point per nonempty batch. Here the loss in (1) buys a distinct extra point per label. The construction is independent of forced companions.

## 1. Private blockers

On a maximum $T$, the blockers of $i\notin T$ are the bare neighbour singletons and the pairs forming triangles with $i$, all inside $T$. Discard each prescribed maximum and its single-swap entrants. As in [the two-entrant bound](StrictRequests.md#1-at-most-two-entrants-per-position) this costs at most $3mC$ points. Indeed entrants replacing the same $t$ form a clique in its triangle-free neighbourhood. For each remaining candidate $i$ fix two disjoint blockers on each $T$. They exist since a pairwise intersecting family of singletons and edges in a triangle-free link has a common point, giving a swap.

Write $F_T(i)$ for the union of the two chosen blockers. Draw an arc from $i$ to each other candidate adjacent to any point of any $F_T(i)$. There are at most $4m(C-1)$ such arcs per tail. Every degree is at most $C$ by safety of the neighbourhood, and each point used already sees $i$. In the undirected graph of these arcs also include original adjacencies between candidates. The latter have degree at most $C-2$ since each candidate has two neighbours on the first maximum. Every induced subgraph therefore has average degree at most $8m(C-1)+C-2$. Greedy removal of a minimum-degree point and its neighbours gives (1), or the same bound using the actual candidate count in the numerator.

For each $T$, the sets $F_T(i)$ for $i\in I$ are disjoint, since any shared point would create an arc. In fact every point of $F_T(i)$ has **only $i$** as a neighbour in $I$. This stronger property is needed below.

## 2. Match through actual forbidden sets

Fix $S,T$ as above. For each $i\in B$ choose **any** one omitted point from each chosen blocker, forming a pair $A_i\subseteq F_T(i)-S$. Both omissions exist since $S$ is safe. Thus $|T-S|\ge2|B|$, proving the numerical bound since $|T-S|=|B|+|E|$.

In $(T\cap S)\cup E\cup\bigcup_{i\in B} A_i$ list all original bare edges and triangles. Each meets $E$ since $T$ is safe and meets some $A_i$ since $S$ is safe. For each independently choose one point $t\in A_i$ in it and one $y\in E$ in it, recording $iy$ with witness $t$. For every such projection these records admit a matching covering $B$.

Indeed for $J\subseteq B$ take the recorded neighbours $P(J)$ in $E$. Then
$$
                    (S-(J\cup P(J)))\cup\bigcup_{i\in J} A_i
$$
is safe. Any new conflict uses a restored point, so cannot involve a retained label by privacy. It was listed and its chosen restored point has owner in $J$, hence its chosen extra was removed. The cap gives $|P(J)|\ge |J|$, proving Hall. The matched records give the asserted paths, with distinct internal points by disjointness. All choices of $A_i$ work, even if chosen after seeing the new maximum.

For example in the [edge-minimal maximum-order graph](DistanceRecovery.md), take any erasure witness $W$ for $ix$ with $i\in I$. Use $S=W-x$. If $x$ belongs to one chosen blocker at $i$ we can choose it as one of the two omissions. The matching nevertheless needs an extra in $W-\{i,x\}$ for $i$, simultaneously with distinct extras for every other selected label.

## 3. Different maxima sharing a pool of extras

Fix one $T$. Take an arbitrary collection of maxima $S$ meeting $I$. Write $U$ for the union of their $B$ sets, $Y$ for the union of their $E$ sets, $q=|Y|$ and $r=\max_S |E|$ (zero for the empty collection). Then
$$
 \boxed{\displaystyle |U|\le 2r(2r+1)q+2r\binom q2
                           =rq(4r+q+1).}                            \tag{2}
$$
In particular $|U|\le 6q^3$. The point of the count is that maxima may make different deletions and the conflict supplying a path can use two extras.

For each $i\in U$, take one occurrence and one path record from section 2. The point $t_i$ of this record belongs to $F_T(i)$, so all these points are distinct even when the maxima differ. For each occurrence the deleted set $D=T-S$ has size $|B|+|E|\le 2r$.

* If the conflict has two extras $y,z$, it is a triangle with $t_i$. In every maximum containing this pair all their common neighbours in $T$ must be absent. Thus any used pair contributes at most $2r$ possible points.
* Otherwise the conflict has a single extra $y$. Consider its fixed family of blockers on $T$. Choose one maximum of the collection using $y$. Its deletions give a cover $K_y$ of that family of size at most $2r$. A point $t_i$ outside $K_y$ must be paired with some $w\in K_y$ in its blocker. If $w$ is retained in the occurrence for $i$, all its blocker neighbours must be deleted there. This gives at most $2r$ possibilities for $t_i$ per such $w$.

To ensure the last retained-point condition, use the following choice for the count. For each $i$ restore just its two points $A_i$ to $S-i$. This would exceed the cap, so some conflict occurs, avoiding other labels by privacy. If its blocker at a single extra uses **both** restored points, choose one in $K_y$, which exists by the cover property. Otherwise the second point of a pair blocker was retained. Thus the count uses one legitimate record per label, with no requirement to use the previously chosen matching across different maxima. At most $2r(2r+1)$ points per extra suffice, proving (2).

At maximum order every label occurs in a maximum, by attaching a point on its neighbourhood as in [CompanionForest](CompanionForest.md). Choose any one such maximum per label. Alternatively choose any incident erasure witness per label and drop the opposite endpoint in the minimal graph. Thus for **every** prescribed $T$ the actual extras used across these choices satisfy
$$
       q\ge (|I|/6)^{1/3},\qquad
       |I|\ge \frac{M(C)+1-3mC}{(8m+1)(C-1)}
$$
at a first failure, $M(C)=R(3,C+1)-1$. In particular a bounded pool cannot support all the labels when $m=o(M(C)/C)$ as $C$ grows. This uses the [unbounded Ramsey ratio](ReturnSlots.md#2-a-recovery-theorem).

## 4. Scope

A single extra can pay twice in different maxima. Take $T=\{a,b,c,d\}$ with the single edge $ac$, add $x$ seeing just $a,b$, $z$ seeing just $c,d$, and $y$ seeing just $a,c$. The only triangle is $acy$. The set $T$ is safe, and any selection using either label $x,z$ must drop two points per label, with only $y$ available as compensation. Without labels, taking all five remaining points is impossible. Thus the rank is four. Both $\{x,y,c,d\}$ and $\{z,y,a,b\}$ are maxima, with the same extra $y$. This control is below first-failure order.

The matching is simultaneous inside one maximum. The reuse estimate requires only the common old maximum and common private blockers. Neither result gives a universal contradiction when the other maxima can draw on a large pool. [Checks](entrant_paths.py) verify the projection test and reuse on local controls. These are symbolic paper arguments.
