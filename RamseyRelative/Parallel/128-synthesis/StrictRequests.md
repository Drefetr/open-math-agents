# One independent family against several prescribed maxima

**Result.** Let $G$ be any four-clique-free graph of order $n$ and safe rank $C>0$. Prescribe any $m\ge1$ maximum safe sets $T_1,\ldots,T_m$. There is an independent set $I$ disjoint from their union, with
$$
 \boxed{\displaystyle
 |I|\ \ge\ \frac{n-3mC}{(2m+1)(C-1)}}                               \tag{1}
$$
for $C>1$, such that for every $a$ and every nonempty $B\subseteq I$,
$$
 \min\{|X|: X\subseteq T_a,\ (T_a-X)\cup B\text{ safe in }G\}
                         \ \ge\ |B|+1.                              \tag{2}
$$
The family can be ordered with short certificates proving (2) for all subsets simultaneously. The construction works even if there are no [forced companions](CompanionForest.md). The maxima need not have been obtained by the same construction. They must all be maxima of the **same** graph with the same supports.

At first-failure order put $n\ge M(C)+1$ in (1), where $M(C)=R(3,C+1)-1$. In particular one may let both $m$ and the guaranteed family size grow whenever $m\to\infty$ and $m=o(M(C)/C)$, using [the unbounded Ramsey ratio](ReturnSlots.md#2-a-recovery-theorem). This applies both at prescribed failure order and at [maximum order](DistanceRecovery.md).

## 1. At most two entrants per position

A safe set avoids triangles and edges in no triangle. For $x\notin T$ the blockers at $x$ on a maximum $T$ are the singletons of bare neighbours in $T$ and the pairs in $T$ forming triangles with $x$. This family is nonempty. A swap at $t\in T$ is possible exactly when $t$ is in every blocker.

All entrants possible at the same $t$ lie in $N(t)$ and form a clique. Indeed two nonadjacent entrants could be inserted together after removing $t$. As $G[N(t)]$ is triangle-free, there are at most two. If two occur, say $x,y$, then the edge $xy$ has tip $t$. Its obstruction after removing $t$ must be a triangle with another point of $T$. Also both $tx$ and $ty$ are marked, so the blockers requiring $t$ include triangles $xtu$ and $ytv$ with $u,v\in T$. Here $u\ne v$ by four-clique exclusion. Thus an improvement to $2C$ for the total number of distinct entrants is
$$
             C+|\{t\in T:\deg_{G[T]}(t)\ge2\}|.
$$
Repetitions across positions only help.

Remove each prescribed maximum and all its single-swap entrants from consideration, taking the union of exclusions. At least $n-3mC$ candidates remain. At each maximum every candidate has two disjoint blockers. Otherwise the blockers would have a common point, since a pairwise intersecting family of edges is a star or contains a triangle, and the link is triangle-free. A singleton among pairwise intersecting blockers itself gives a common point.

## 2. A greedy certificate which survives all projections

For each $a$ start with $D_a=\varnothing$. Choose a remaining candidate $x$ nonadjacent to every earlier choice, having at each $T_a$ a blocker $F_a(x)$ disjoint from the current $D_a$. Stop when this is impossible. At each choice record the following separately for each maximum.

* Record $F_a(x)$ and two disjoint blockers at $x$. They can be recorded on at most four points. If some blocker is disjoint from $F_a(x)$ use these two. Otherwise any disjoint pair must each meet $F_a(x)$ and their union contains it, since it has size at most two.
* Add all recorded points to $D_a$.

Only the first blocker must avoid all earlier points. The two disjoint blockers need not both be fresh. For a nonempty subset $B$ of the chosen labels, its first label requires two points to meet the recorded blockers. Each subsequent label contributes a fresh disjoint requirement, also disjoint from those first two blockers. This proves (2), since inserting $B$ requires meeting every blocker. Indeed for an independent $B$ this transversal condition is exact.

Choose any one representative from every actual blocker, independently at each maximum. The union of representative lists over $B$ has size at least $|B|+1$ by (2). Thus every projection admits a matching avoiding any prescribed one point and a labelled forest as in [the strict Hall proof](CompanionForest.md#3-strict-hall-and-the-forest). Neither the labels nor their order change with the projection.

## 3. Counting what the stopping rule costs

Put $s=|I|$. Every degree is at most $C$ because an open neighbourhood is originally safe. Among candidates the chosen labels and their neighbours account for at most $s(C-1)$ points. Indeed every chosen label has at least two distinct neighbours in $T_1$, outside the candidates.

Every other candidate has all its blockers on some $T_a$ met by $D_a$. It therefore has at least two neighbours in $D_a$, by the disjoint blockers. Each point of $D_a$ has at least one chosen neighbour by construction, leaving at most $C-1$ incidences to these other candidates. Since $|D_a|\le4s$, counting incidences gives
$$
              n-3mC\le s(C-1)+\sum_a |D_a|(C-1)/2
                       \le (2m+1)s(C-1).
$$
One can replace $n-3mC$ by the actual number of candidates throughout.

For an already independent candidate pool $P$ there is an alternative
$$
                         |I|\ge |P|/(4m+1).
$$
Run the construction inside $P$. For each $a$, all unchosen candidates charged there can enter simultaneously after removing $D_a$, by independence and the full blocker test. Hence at most $|D_a|$ are charged there. This argument uses the full sets of blockers at stopping, even though the certificates kept for chosen labels are short.

## 4. What the bound can and cannot force

At maximum order every vertex occurs in a maximum by the one-site argument of [CompanionForest](CompanionForest.md). Thus if (1) is positive, every chosen label actually occurs in a further maximum, and **every** maximum meeting $I$ has at least one additional outsider beyond those labels relative to **each** prescribed maximum. Indeed if $S$ is such a maximum, take $B=S\cap I$ and $X=T_a-S$ in (2), using $|T_a-S|=|S-T_a|$.

In the edge-minimal choice of [DistanceRecovery](DistanceRecovery.md), this applies to every erasure witness at every edge $xy$ with $x\in I$. For a safe $(C+1)$-set $W$ after erasure, $W-y$ is a maximum through $x$. Thus $W-\{x,y\}$ contains a point outside $T_a\cup I$ for every $a$. The points may differ with $a$.

The restriction to a subfamily is essential. In one module take disjoint edges $ab,cd$ and two independent vertices $x,y$ adjacent to all four endpoints. The cap is four. The four endpoints form a maximum and both outsiders require two removals individually. Together they require just two, with maximum $\{x,y,a,c\}$. Thus the full set of candidates need not satisfy (2). Disjoint copies preserve the obstruction and require omitting at least half the candidates. This is below first-failure order and does not show sharpness of (1).

The construction gives many requests with strict exchange cost on prescribed maxima. It does not force the next maximum to use only those requests as entrants, or force a common companion across all maxima. Those stronger conclusions would require additional information. [Checks](strict_requests.py) exercise the two-entrant bound, simultaneous construction and all-subset test. The general arguments are on paper.
