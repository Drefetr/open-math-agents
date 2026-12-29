# Six crossing constraints force signing deletion distance at least three

## 1. The residual equality

Use the hypotheses of [39 §§2–3](https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/README.md). At safe cap $C$, assume the comparison at all smaller caps. Outside $s\le\min(a,b)-2$ vertices take two blocks $U,V$ of ambient safe ranks $2\le a,b<C$ with $a+b=C+1$. Assume six listed crossing bare pairs or triangles in $U\cup V$ witness the violation of **every** pair of ambient maxima. Other constraints are allowed. Write $M=M_3$. A block top is an ambient maximum. A listed index is used by a top if its entire local part is present.

**Claim.** The comparison holds whenever deleting at most two vertices permits a good signing. In a failure $U,V$ may be named so $U$ is noncolourable and $V$ stays noncolourable after any one deletion. In particular this is a result about the least deletion distance, irrespective of an adaptive rule. Section 4 handles intersecting removable links.

For completeness, let $t_U,t_V$ be the minimum vertex costs of hitting all block tops. The two families of used index sets cross-intersect, so their minimum hitting numbers sum to at most seven. Indeed, if $h$ indices are needed to hit the first family, one member avoids any specified $h-1$ indices and hits the second family. Taking one local vertex per hitting index gives $t_U+t_V\le7$. For $u=|U|,v=|V|$ intrinsic restriction and induction give $u-M(a-1)\le t_U$, $v-M(b-1)\le t_V$, and $u\le M(a),v\le M(b)$.

If comparison fails then $C\ge8$ by the small-link argument of 39. The merge (B+) at $(a-1,b-1)$ with one further rank gives a bonus $\min(a,b)+4$. Therefore all inequalities are tight, $s=\min(a,b)-2$, and the size excesses equal $t_U,t_V$. The single-drop merges $(a-1,b)$ and $(a,b-1)$ force both costs at least three. Name the cost-three block $U$. The other cost is four. We have $a\le b$, since $a>b$ would already pay $s+3$ by the first single drop.

Every four indices occur as an exact $U$ trace by avoiding the other two and using cross-intersection. Every three occur as an exact $V$ trace. The constraints are vertex-disjoint, since two sharing a vertex save a point in realizing a hitting set of indices containing both. Fix any one representative per index in each block. Each representative graph is triangle-free by simultaneous safety. The six on $U$ contain an independent triple. Indeed a vertex of degree at least three suffices, or some vertex has at least three non-neighbours among which two are nonadjacent. A new bare vertex on that triple is safe-cap preserving because every $U$ top uses at least four representatives. Smaller-cap comparison gives $u+1\le M(a)$. If $a<b$, this extra unit pays $s+4$ using $(a,b-1)$, impossible.

Thus $a=b$ and $u=M(a-1)+3$, $v=M(a-1)+4$. Since $M(a)\ge v$ and the merge at $(a-1,a)$ would pay if $M(a)>v$, we have **$v=M(a)$**. For any representatives on $V$ there is no independent four-set, since it would meet every top and admit a bare attachment as above.

## 2. An order test that forces simultaneous hits

Suppose a triangle-free graph of order $M(a-1)+t$ and independence at most $a$ has $k$ distinguished labels, with every independent $a$-set using at least $k+1-t$ of them, $1\le t<k$. Then the $k$ labels are independent. Delete any $t-1$ of them. The remaining order forces an independent $a$-set, and it must use every remaining label. Any pair can survive together. Every $t$-subset hits every top, so one can gain $\min(2,\lfloor k/t\rfloor)$ using disjoint such rows, joining the sites when there are two. This preserves triangle-freeness and the cap.

At $(k,t)=(6,3)$ on $U$ or $(6,4)$ on $V$ this exceeds $M(a)$. Thus neither block can be signed even on its own. In fact no same-order triangle-free comparison retains even that one count on the top traces. A signing with recomputed marks gives such a graph by intrinsic safety. This illustrates the precise limit of using only a smaller-cap order hypothesis.

There is an intrinsic version. In either block remove a point from each of $t-1$ distinct parts. The remaining order forces an intrinsically safe $a$-set by smaller-cap induction. It must contain all surviving whole parts. Thus any edge among points of the six parts, even inside a part, has a triangle witness surviving every such deletion sparing its parts. A bare edge would be forbidden. The same argument applies after any sequence of edge changes only shrinking the family of intrinsically safe sets. In particular no partial signing of 37 that splits every touched triangle can touch such an edge. Orient that edge to survive and erase the opposite sign, which makes it bare and pays every lost triangle. Both blocks have an interface edge by the bare attachment tests. At either endpoint of any such edge, its spoke belongs to a nonbipartite component of the link restricted to thick opposite edges. Otherwise sign the spokes in that component by shores and supply a missing sign on each touched single-witness opposite edge as in 37 §4. This would give precisely the forbidden partial signing.

## 3. The cost-four block stays noncolourable

Suppose $V-x$ is signable. On either side of one signing the order is $M(a-1)+3$. Every independent $a$-set must use at least three whole parts, in the original sense.

* If $x$ lies in a part, remove representatives from any two of the other five parts. The remaining order is $M(a-1)+1$. The independent $a$-set it forces must contain the three surviving whole parts. Any two of the five can be kept, so no side edge runs among the five parts. Using both signs makes the five representatives host-independent, impossible.
* Otherwise take any six representatives. Removing any two forces an independent triple among the four left. Two disjoint edges in this side would violate that test on their four endpoints. Thus the side graph on the six representatives is a star with possible isolates, or empty, since it has no triangle. The two sides together cover the host edges there with at most two centres. Again four representatives would be independent.

The same counting shows that two deletions making $V$ signable cannot meet two distinct parts. Four whole parts would remain, and removing a point from any one of them would force the other three simultaneously on each side. These arguments use only the directions of safety justified by induced restriction and a good signing.

## 4. Consequence for the three-deletion question

Take three mutually nonadjacent roots with a good signing off them. Suppose each full spoke formula is inconsistent and removing any one clause makes it satisfiable. No pair premise is required here. For a root $r$, let $P_r$ consist of $r$ and all endpoints of its clauses.

**If two $P_r$ intersect, the six-constraint comparison holds.** Delete the common point and the third root. Keep the terminal signing on remaining labels. For each restored root one or more clauses have disappeared, so the remaining spokes can be signed separately. No triangle uses two roots. This contradicts §3 and the noncolourability of $U$, since every signing-deletion set meets $U$ at least once and $V$ at least twice.

Even with disjoint $P_r$, every choice of one label per $P_r$ is a signing-deletion set by the same argument. Thus a failure requires one entire $P_r$ in $U$ and both others entirely in $V$. To see this, choose the three roots first, then vary just one choice at a time. The counts $1,2,0$ in $U,V$ and the separator cannot change. Further, the two sets assigned to $V$ cannot supply labels in two distinct local parts, one from each set, by the end of §3. No assumption about the old edit price was used.

The residual six-constraint case with such disjoint obstructions remains open. A generic first failure need not have a six-constraint partition.
