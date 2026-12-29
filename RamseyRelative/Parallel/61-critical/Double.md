# When both triangles are compulsory

Use the minimum host of [the report](README.md). An edge is **double** if it lies in exactly two triangles. Call it **compulsory** here if every intrinsic $(C+1)$-set after erasing the edge contains both triangles' vertices. Call an edge thick when its multiplicity is at least two. A triangle is private if it is the only triangle in some bare-free $(C+1)$-set of the original host.

## 1. What fails when there is no private witness

For a compulsory double $uv$, both other sides at each tip have multiplicity at least two, since otherwise the deletion makes one of them bare inside every witness. Thus neither triangle is private. Conversely if neither is private, both are compulsory by edge criticality. This gives a dichotomy even when the original edge has a triangle with a thin side.

After erasing $uv$, the remaining marked edges still admit **no nonzero partial signing** (every touched triangle must have both signs). More generally this holds at multiplicity $k\ge2$ if all $k$ tips are compulsory. To see this, suppose there is such a signing after erasure. All other marked edges survive marked. If no star triangle has any signed spoke, leave $uv$ unsigned, giving a forbidden partial signing of the original. Otherwise sign $uv$ to split at least one touched star triangle. Flip all signs so $uv$ is positive. Erase all positives. All negatives become bare, since every triangle containing a negative has a positive. Thus every old triangle is paid internally except possibly a proper subset on $uv$. By minimality there is a bare-free $(C+1)$-set with old triangles confined to that subset. It would be safe after erasing just $uv$, impossible. This argument transfers rigidity, with no claim that the new graph is capped.

There is a further restriction on chains. Join old triangles along double edges as in [37 §4][37]. The subgraph induced by nonprivate triangles consists of **paths in a single fan or stars with at most three leaves**, allowing isolated vertices. In fact each full component is a tree or an odd unicyclic graph by 37, with every triangle private in the unicyclic case. On any simple odd-length path, sign the successive shared edges alternately starting and ending positive. Erase positives. Negatives become bare, paying the internal triangles, and the only unpaid triangles are the ends. If both ends are nonprivate, their union must occur in a bare-free $(C+1)$-set containing no other triangle.

In particular on a three-edge path the first and third shared edges must meet the **same** endpoint of the middle shared edge. Otherwise the two end triangles together contain all three shared edges and span both internal triangles. Consequently on longer paths the shared edges all have a common vertex. At a degree-three node, extending any branch by one step violates this test with one of the other two branches, since they meet opposite endpoints of that branch's first edge. This proves the classification. It does not assert that the host has such a chain.

## 2. Paying a connected family at one centre

Write $B_s$ for the original bare neighbours of $s$. In its marked link let $D_s$ keep just the edges of multiplicity at least two in the host. Write
$$
 \omega_s=|B_s|+\tau(D_s),\qquad \Delta_j=M(C)-M(C-j)
$$
where $\tau$ is vertex cover number. This is the cost in [37 §6][report37].

**Theorem.** Let $Y$ be a nonempty independent set of neighbours of $v$ with each $vy$ a compulsory double. Put
$$
 S=\{v\}\cup Y,\quad j=|S|,\quad Z=N(v)\cap N(Y),\quad B=\bigcup_{s\in S} B_s .
$$
Here $N(Y)$ is the union of open neighbourhoods. Suppose the incidence graph between $Y$ and $Z$ is connected. Then
$$
 \boxed{\displaystyle \Delta_j\le |B|+\sum_{s\in S}\tau(D_s)
 =\sum_{s\in S}\omega_s-\left(\sum_{s\in S}|B_s|-|B|\right).} \tag{1}
$$
Thus one compulsory double needs combined cost at least eight. Two at a common centre sharing a tip need at least thirteen in total, excluding three costs of four. Their other ends are automatically independent since otherwise a spoke would have both the shared tip and the other end as adjacent tips. Three such spokes in a connected incidence graph require at least eighteen for $j=4$ if the ends are independent. More generally use the recursive allowance of [60 §1](../60-synthesis/Bridge.md) when $C-j\ge3$.

**Proof.** The set $S$ is ambient safe. The two tips of each $vy$ lie in $Z$. Every edge in the incidence graph and every $vz$ is thick by §1. The sets $Z,B$ are disjoint since any contact from $Z$ into $Y$ closes a triangle at $v$.

Regard each $y$ as an edge between its two tips in a connected multigraph on $Z$. If this graph has a cycle, charge all of $Z$. A spanning tree plus an extra edge supplies a matching from $Z$ into $Y$ by orienting the cycle and then orienting trees outwards, also for a two-edge cycle. For a tree, omit one leaf $z_0$ from the charge. Orient away from it to match all other tips. Denote the charged set by $Z'$. Every $y$ meets a charged tip. The sole possible unpaid triangle with two points in $S$ beyond the deletions below is $v y_0 z_0$, with $y_0$ the leaf edge. It is nonprivate.

Delete $S,B,Z'$. Cover each $D_s$ induced on what remains by a minimum vertex cover $F_s$, all chosen on this same domain. For $v$, the deleted vertices contain the matching of size $|Z'|$ in $D_v$. For each $y$, they contain an edge $vz$ of $D_y$ with $z$ charged. Hence
$$
 |F_v|\le\tau(D_v)-|Z'|,\qquad |F_y|\le\tau(D_y)-1.
$$
Remove the union of these covers to leave $R$. A safe $(C+1-j)$-set there could return all of $S$. No bare conflict is present. A triangle using just one returned point $s$ would need an uncovered thick edge or an edge with sole witness $s$. The latter is intrinsically bare in $R$. The only remaining possible triangle is the omitted one, which cannot occur as a sole defect. This proves $S(R)\le C-j$.

The total removal is at most $1+|B|+\sum_s\tau(D_s)$. Smaller-cap comparison gives $|R|\le M(C-j)$ by order alone, proving (1).

## 3. How much the forced traces can overlap

If (1) is tight, every removal count is exact, $|R|=M(C-j)$, and the $F_s$ are pairwise disjoint. The $B_s$ can still overlap. For the overlap assertion below use only **exclusive** bare contacts
$$
 B_s^\circ=B_s-\bigcup_{t\ne s,\ t\in S} N(t),\qquad P_s=B_s^\circ\cup F_s .
$$

For **every** $d\in B\cup Z'\cup\bigcup_s F_s$ there exists an intrinsic top $U$ of $R$ of size $C-j$ such that $U+d$ is safe in $G[V(R)\cup\{d\}]$. Indeed the latter host exceeds $M(C-j)$, so by smaller-cap comparison it has a safe set of size $C+1-j$. It must use $d$. Even if $d$ restores a lost mark on $R$, the proof of §2 still returns $S$ to a set missing $d$, since an edge with sole witness in $S$ stays bare. On dropping $d$ from a set containing it, no internal edge can lose its only support, since that would have been a triangle with $d$.

For a fixed $s,U$ the points $d\in P_s$ admitting this lift form a clique, with any two of them having a common neighbour in $U$. Indeed two nonadjacent lifts $d,e$ could be used together with $U$ and $S-\{s\}$. For any other returned point $t$ a lift in $B_s^\circ$ misses $t$ entirely. A lift in $F_s$ is outside $B$, $Z'$ and $F_t$. It could equal the omitted tip $z_0$, which allows only the same nonprivate exception with two returned points. All thick edges in its link on the domain of the covers are covered. Thin edges with sole witness $t$ are forbidden already in the individual lifts. Thus the only possible defect besides a triangle through $d,e$ and $U$ is the single omitted nonprivate triangle. If $de$ is present it is marked through $s$, and a triangle with a returned $t$ is excluded by its cover or, for a thin edge, by the support $s$. This proves the common-neighbour assertion as well.

Since $P_s\subseteq N(s)$, a clique has size at most two and a bare contact is alone. In particular the number of distinct intrinsic tops on the **same** $R$ is at least
$$
 \max_{s\in S}\big(|B_s^\circ|+\max\{\alpha(G[F_s]),\lceil |F_s|/2\rceil\}\big).
$$
Indeed an independent set of lifts requires distinct tops and each top covers at most two lifts. On a single double, all bare contacts are exclusive. Neither the intrinsic lifts nor their overlaps need survive replacement of $R$ by a triangle-free comparison.

[37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Incidence.md
[report37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/README.md
