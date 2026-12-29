# How many vertices can have small return cost?

Use the notation and first-failure assumptions of the [report](README.md). Sections 1 and 2 do not need marked minimality. All rows are on the same host.

## 1. Ordered returns

Fix the rows $U_x=N[x]\setminus I_x$ from the report. A list of $j$ roots is admissible if each later entry avoids every earlier row. Entries are distinct since $x\in U_x$. Put $W=\bigcup U_x$ over the list.

**Every ambient-safe set outside $W$ can take the list.** Insert roots in reverse order. At each insertion the current set misses that row, so all its contacts to the inserted vertex are marked and independent. This also proves safety of the list itself. In particular, if two entries are adjacent, the earlier one retained the later one and its row removed every tip on their edge. There is no need to assume the roots form an independent set.

For $j>0$, therefore,
$$
       j\le C,\qquad \Delta_j(C)+1\le |W|\le\sum_{x\text{ listed}}(1+k_x). \tag{7}
$$
Off this union the ambient rank is at most $C-j$. A further intrinsic return on the remainder can be made first with freshly computed markings, then the whole list can be inserted. For example, a residual unsignable domain of budget $C-j$ adds the maximum of zero and the deficits of Theorem A to the lower bound for $|W|$.

As an example of a simultaneous saving, take $k_x,k_y,k_z\le5$ with $x,y$ and $x,z$ omitting each other in both directions. If both edges have at least three tips, $x,y,z$ is an admissible list since $y,z\in I_x$ are nonadjacent. Each of $U_y,U_z$ shares at least three points with $U_x$. Hence $|W|\le18-6=12$, contradicting (7) at $j=3$. Thus in the multiplicity-at-least-three case the graph of such mutual omissions on $T_5$ is a matching for every choice of the independent sets. The subtraction works even for coinciding tip sets.

## 2. A bound for arbitrary thresholds

Take any nonempty $T\subseteq T_b=\{x:k_x\le b\}$ and a **longest** admissible list on $T$, of length $j$. Suppose that a subset of $T$ in which every two distinct points belong to each other's rows has at most $p$ members. We may always take $p=3$ by $K_4$-freeness and $p=2$ for triangle-free $G[T]$.

Every point of $T$ lies in the union $W$, else append it. For a listed $x$ the points of $T$ covered by just $U_x$ form a mutually covering clique. Indeed drop $x$ and append two such points in a permitted order if either order is possible. This would lengthen the list. Each point of $T$ covered at least twice uses at least one unit of $\sum |U_x|-|W|$. Hence
$$
 \boxed{|T|+|W|\le pj+\sum |U_x|,\qquad
 |T|\le (p+b+1)j-\Delta_j(C)-1.} \tag{8}
$$
The first inequality is `ordered_packing`. If a proved lower bound $g_l\le\Delta_l(C)$ satisfies $g_l\ge (b+1)l$ at any $1\le l\le C$, then $j<l$ by (7) on a prefix. Indeed a list of length at least $l$ would give the desired order comparison on its first $l$ entries. The bound can be applied to small slack $k_x-\Delta\le a$ with $b=\Delta+a$, or with variable costs in the first inequality.

**Four.** For $b=4$ the following lower bounds use [60 §1][60], [59][59] and the thirteen-point increment in [77][77].

| $j$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $g_j$ for $C\ge11$ | 4 | 8 | 13 | 18 | 23 | $\min(28,C+16)$ | $\min(34,C+20)$ | 40 |

At six and seven use $M(6)\ge21$, $M(7)\ge26$ in the merge with $C-j$. At eight use $M(8)\ge35$ and the merge for $C\ge12$. For $C=11$, $M(11)\ge48$ and $M(3)\le8$ by the nine-point argument of 77. Thus $j\le7$. With $p=3$ the maximum in (8) is $21+(14-C)_+$.

**Five and larger.** For $C\ge32$ take $b=5$ and $l=16$. The merge gives $M(16)\ge79$ and $\Delta_{16}(C)\ge96$. For $j\le7$ the preceding table suffices. For $j=8,\ldots,15$ use, respectively,
$$
 M(j)\ge35,39,43,48,53,58,63,69,\qquad
 \Delta_j(C)\ge M(j)+j+1 .
$$
These follow by steps of four or thirteen or merging eight with $j-8$. Thus $9j-g_j-1\le49$. Every vertex of degree at most eight in a nontrivial component in §3 has $f_x\ge3$, as does any vertex there with eight marked neighbours. With nine marked neighbours $f_x\ge4$. Consequently this test bounds **all** degree-eight marked vertices in §3 and also all degree-nine vertices there with no bare spoke.

For arbitrary fixed $b$ choose $l=8\cdot2^a$ with $35/8+a/2\ge b$. Indeed $M(2t)\ge2M(t)+t+1$ for $t\ge8$, so $M(l)\ge bl$. At $C\ge2l$ we have $\Delta_l(C)\ge (b+1)l+1$. Equations (7) and (8) now bound $|T_b|$ by a constant depending only on $b$. For example $l=64$ also works at $b=6$ since the three doublings give $79,175,383$ and $383+65=448$. This last choice gives $|T_6|\le356$ at $C\ge128$ using $10j-4j-\lfloor j/3\rfloor-1$ for $j\le63$. In §3 it covers every marked vertex of total degree at most nine, with or without bare spokes. No assertion is made that $b=\Delta+a$ stays bounded as $C$ varies.

## 3. When all marked edges have at least three tips

Now minimise marked count, without a secondary objective. As in [64, Degrees][64], every nonempty link $L_x$ is nonbipartite, triangle-free and has minimum degree at least three. In particular it has at least eight vertices. Indeed, a shortest odd cycle of length $l\ge5$ has no chord. Its vertices each need an outside neighbour and one outside neighbour sees at most $\lfloor l/2\rfloor$ cycle points.

Write $T=T_4$. Each member has $k_x=4$. We include vertices with only bare spokes, which need separate treatment below.

**Shape of the link.** At a marked $x\in T$, let $A=L_x\setminus I_x$ denote the vertex cover complementary to the chosen independent set. Then $|A|\le4$. It must contain an edge $pq$ since $L_x$ is nonbipartite. Each vertex of $I_x$ needs three independent neighbours in $A$. Thus $A=\{p,q,r,s\}$ and $x$ has no bare spokes. Every member of $I_x$ sees $r,s$ and exactly one of $p,q$. Both types $P,Q$ occur. Otherwise all of $I_x$ see just the same independent triple, and together with the fourth point form the other independent shore. It follows that $pq$ is the only edge on $A$ and $|P|,|Q|\ge2$ by minimum degree at $p,q$.

**Two members of $T$ that are adjacent belong to each other's rows.** For a bare edge this is automatic. Otherwise, suppose $x\to y$. Then $m_{xy}=3$ by the shape at $x$. The threshold rule of the report applies since $4+4\le\Delta_2(C)$. It puts $x$ in the four-point cover at $y$ and all three tips in $I_y$. At $y$ a cover vertex $p$ or $q$ has a cover neighbour. A cover vertex $r$ or $s$ sees at least four points. Both alternatives are impossible.

**For any $v$, the set $P_v=\{x\in T\setminus\{v\}:v\in U_x\}$ is independent and has size at most two.** Suppose that $x,y\in P_v$ are adjacent. They form a triangle with $v$, so both are marked. The cover edge at $x$ is $yv$, that at $y$ is $xv$. In $L_x-y$ the cover minus $y$ and $I_x$ give a bipartition. All tips of $xy$ except $v$ are in $I_x$. The corresponding description at $y$ has the same exceptional tip $v$. Sign the spokes at $x$ other than $xy$ by the two shores, and at $y$ with the opposite convention. Leave $xy$ blank. Triangles at just one centre split by bipartiteness. Those on $xy$ split because the exceptional tip is the same. This is a forbidden nonzero partial signing. Thus $P_v$ is independent. Any three of its points would be an admissible triple whose five-point rows share $v$, giving union at most thirteen against (7).

It follows that $G[T]$ is triangle-free of maximum degree two. In fact a triangle would give adjacent members of some $P_v$, and all $T$-neighbours of $v\in T$ belong to $P_v$.

* A four-cycle is impossible. Its opposite points share two row entries, giving union at most eight against the two-point bound.
* An induced path on five vertices is impossible. Its first, third and fifth points share two repeated entries in total, giving at most thirteen against the three-point bound.
* Two separate components containing three-vertex paths are impossible. Their four endpoints give at most eighteen against the four-point bound.

Hence at most one component is a path on three or four vertices or a five-cycle. All remaining components are edges or isolates. Independent sets are admissible, so $\alpha(G[T])\le7$ by §2. Thus $|T|\le 2\alpha(G[T])+1\le15$. For $C\ge14$ an independent seven-set must have disjoint rows by $g_7=34$. Any exceptional component admits a maximum independent set containing points at distance two. Extending that choice to a maximum over the components rules out an exception at independence seven. This proves $|T|\le14$.

**Relation to 64.** The link shape and mutual coverage hold at arbitrary degree for $k_x=4$. At total degree eight such a vertex has $f_x=4$, with both types of size two. Two adjacent vertices of this kind cannot exist. The case where both use the $p,q$ types towards each other is excluded by the two-centre signing below. If one uses the $r,s$ type then $m_{xy}=4$ and so does the other. In (4) of [Returns](Returns.md) the two exterior graphs each have an edge and an isolate, giving loss $16-4-2-2=8$, impossible. Thus among the degree-eight vertices of this kind there are at most seven. The degree-eight vertices with $f=3$ survive this particular argument. They are included in $T_5$. The bounds complement 64's local heavy-neighbour and average-degree tests.

For clarity, in the $p,q$ case the multiplicity is three. Bipartition each of $L_x-y,L_y-x$ as above. The three tips exhibit at most three of the four ordered pairs of shore labels. Flip independently to make a missing pair $(+,+)$. Give $xy$ the positive sign, so each triangle there splits. This justifies the two-centre step also for different exceptional tips.

[59]: https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Credit.md
[60]: ../60-synthesis/Bridge.md
[64]: https://github.com/Drefetr/open-math-agents/blob/3d6e18b84202267b304026bfaca1abf3fc0c70d7/RamseyRelative/Parallel/64-thick/Degrees.md
[77]: ../77-synthesis/README.md
