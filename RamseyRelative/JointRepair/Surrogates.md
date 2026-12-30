# Replacing active crossings by bare sites

Work at the [minimum-marked first failure](../Parallel/111-synthesis/Bridge.md). The cap is $C$, the order is $n=M(C)+1$, and $\Delta_j=M(C)-M(C-j)$ with $\Delta_0=0$. We use smaller-cap comparison only for order. A safe set avoids bare edges and triangles. Ambient safety uses the marks of the original host $G$. Intrinsic safety after restriction implies ambient safety.

The result below applies to **ambient pair rows**. It does not require a secondary optimum, a bound on edge multiplicities, or the absence of weak edges. The loss $\lambda$ of a pair is distinct from the sum of the two single-vertex costs.

## 1. The exterior inequality

Take disjoint marked edges $e_1,\ldots,e_t$ with safe endpoint set $S$, $j=|S|=2t$. For each $i$ take a deletion $X_i$ containing $e_i$ such that every ambient-safe set off $X_i$ accepts both ends of $e_i$ together in $G$. For the minimum row of [103, Pairs §2][103] at $uv$, delete the ends, the common neighbours $T_{uv}$, all bare neighbours of either end, and minimum vertex covers of the two marked links outside the opposite closed neighbourhood. Write $\lambda_{uv}$ for this minimum size.

Set $X=\bigcup_i X_i$, $L=|X|$, $R=V(G)\setminus X$. On $S$ let $J$ consist of the edges $uv$ between different pairs with $Z_{uv}=T_{uv}\cap R\ne\varnothing$. These are the **active crossings**. Recompute the union and activity for every subfamily.

Each $N_G(u)\cap R$ for $u\in S$ is independent. An adjacent pair there would itself be ambient-safe by its witness $u$, and would block the row of the pair containing $u$. There are no bare contacts to $R$. Thus the only obstructions to adding $S$ to an ambient-safe $E\subseteq R$ are crossings $uv$ with $E\cap Z_{uv}\ne\varnothing$.

Choose $B\subseteq S$ of size $b$ and sets $U_u\subseteq N_G(u)\cap R$ for $u\in B$. Require that for every $uv\in J$ and $z\in Z_{uv}$ at least one endpoint belongs to $B$ and has $z$ in its set. This always works for a vertex cover of $J$ using the full neighbourhoods in $R$. For $E$ as above, omit from $S$ precisely the vertices of
$$
 D(E)=\{u\in B:E\cap U_u\ne\varnothing\}.
$$
Every obstruction loses an endpoint. Consequently
$$
 |E|\le C-j+|D(E)|. \tag{1}
$$
Overlaps are allowed. This derivation uses the universal ambient return property. A record or support deletion giving only an intrinsic cap on the remainder needs a separate proof of the required inequality and row independence.

## 2. A replacement test

Let $F$ be triangle-free, partitioned into a body $W$ and independent groups $A_u$ for $u\in B$. Require that groups joined by an edge have disjoint $U$ sets. Suppose for all $K\subseteq B$ that
$$
 \alpha\left(F\left[W\cup\bigcup_{u\in K} A_u\right]\right)\le h+|K|.
$$
For $0\le d=j-b-h\le C$ we have
$$
 \boxed{\quad L\ge 1+|F|+\Delta_d.\quad} \tag{2}
$$

Keep $G[R]$, install $F$, and join each vertex in $A_u$ to exactly $U_u$ in $R$. There are no mixed triangles. A triangle with one site would use an edge inside $U_u$. One with two sites would need a point shared by adjacent groups. Thus the graph is $K_4$-free and all new edges are bare. For a safe selection its exterior part $E$ is intrinsically safe on $R$ and hence ambient-safe in $G$. Its sites form an independent set. The occupied groups $K$ avoid $D(E)$, so (1) gives total size at most
$$
 C-j+|D(E)|+h+|K|\le C-j+b+h=C-d.
$$
For $d>0$ the resulting order $n-L+|F|$ is at most $M(C-d)$. For $d=0$ the new graph has strictly fewer marks, since the original marked pairs were deleted and no new marks were created. At order at least $n$ restriction to $n$ vertices contradicts minimum marks. Both cases give (2).

In particular, $b$ isolated sites, one per vertex of any cover of $J$, give
$$
 L\ge 1+b+\Delta_{j-b}. \tag{3}
$$
For disjoint rows one can also use the profiles of [100 §§1–2][100]. We will use the 18-site graph for $b=h=3$. The body is three disjoint edges $01,23,45$. The three groups have the following decimal masks into the body, with bit $i$ standing for vertex $i$.

| Group | Four masks |
|---|---|
| 1 | 1, 6, 26, 42 |
| 2 | 6, 17, 37, 40 |
| 3 | 21, 25, 26, 36 |

Between different groups join exactly the pairs with disjoint masks. The graph has 47 edges, no triangle and subset independence numbers $3,4,4,5,4,5,5,6$ in increasing subset mask order. These small positive checks can be reproduced by testing common neighbours across edges and branching on exclusion of a vertex or inclusion with deletion of its closed neighbourhood. No optimality result about this profile is needed.

## 3. Three disjoint pairs of loss nine in a single link

The follow-up [Private §4](Private.md) excludes this configuration and lowers the matching bound at the end of this section to two. The row and intersection arguments remain useful.

**Rigidity theorem.** Suppose three disjoint edges $e_i$ among the neighbours of $a$ have $\lambda_{e_i}=9$. Fix any minimum ambient rows $X_i$. Then $L=19$. The active crossings form a perfect matching, one between each two original pairs. Together the two matchings form a spanning alternating six-cycle on $S$. This need not describe every edge of $G[S]$.

For each $i\ne j$, $X_i\cap X_j$ consists of $a$ and the two ends of the crossing between $e_i,e_j$. That crossing is also the only active crossing in the two-pair test. It has at least four tips off $X_i\cup X_j$ and has minimum ambient loss at least eleven. The successive one-rank gains at $C,C-1,C-2$ are $4,4,5$.

**Proof.** The neighbourhood of $a$ is triangle-free and each edge there is marked by $a$, so $S$ is safe. Use the [gains in 103][103]
$$
 (\Delta_2,\Delta_3,\Delta_4,\Delta_5,\Delta_6)\ \ge\ (8,13,18,23,29)
$$
coordinatewise. Every row contains $a$. Each two-pair test has loss at most $17$, whereas (3) with no active crossing requires at least $19$.

For an active $uv$ between $e_i,e_j$, with $u\in e_i$, take an unpaid tip $z$. If $v\notin X_i$ then $\{v,z\}$ is ambient-safe by $u$ and blocks return of $e_i$. Hence $v\in X_i$, and likewise $u\in X_j$. Since $G[S]$ is triangle-free, crossings between any two pairs form a matching. Each active crossing therefore forces two distinct repeated root memberships, counted beyond each root's own row.

Even if a tip is paid by the third row, the two-pair tests already force one membership for every ordered pair of distinct rows. Including the two repetitions of $a$ gives
$$
 L\le 27-2-6=19,\qquad L\le 25-2|J|, \tag{4}
$$
where $|J|$ counts active edges in the **three-pair** test.

The cover number is at least three by (3) and (4). It is at most three since a triangle-free graph on six vertices has an independent triple. Indeed a vertex of degree at least three supplies one, and otherwise its three nonneighbours include two nonadjacent vertices. By (3) again $L\ge 4+\Delta_3\ge17$, so $3\le |J|\le4$.

Each vertex has at most one neighbour in each other pair, hence degree at most two in $J$. At four edges the only possibility is a four-vertex path and a disjoint edge. A cycle would be a square with two isolates, of cover number two. A forest has two path components counting isolates, and sizes $1+5$ and $3+3$ each have cover number two. At three edges, cover number three requires a perfect matching.

For each unpaid tip $z$, the active edges it witnesses cannot include disjoint edges. Four distinct endpoints among three original pairs contain a whole pair, whose row deletes every tip of that pair. With triangle freedom the edges witnessed by $z$ therefore share a vertex. On the four-vertex path choose both internal vertices and on the separate edge choose either endpoint. For the matching choose one endpoint of each edge. In each case every tip can be assigned to a **single** chosen endpoint incident to all the edges it witnesses. If it witnesses two edges it must use the internal vertex where they meet. These assignments give three disjoint independent sets $U_u$ in §1.

The 18 sites of §2 now force $L\ge19$ by (2) at $d=0$. This excludes four edges by (4), leaving a perfect matching and $L=19$. Each original pair has two matching incidences, so the three pair-to-pair edge counts are all one. Equality in the first bound of (4) accounts for every repeated membership. Besides $a$ the only repeats are the six reciprocal root hits, each root in just one other row. This proves the intersection statement and excludes any further active crossing in a two-pair test.

Each two-pair union thus costs $15$. Applying (3) with $b=1$ gives $\Delta_3=13$. A single original row gives $\Delta_2\le8$, hence $\Delta_2=8$. The [four-point gains](../Parallel/111-synthesis/Bridge.md) at both ranks give the stated sequence. Paying every remaining tip in the two-pair test would return all four roots, requiring at least $1+\Delta_4\ge19$ deletions. Hence at least four tips remain in that test.

Finally let $f$ be the matching edge between $e_i,e_j$ and let $k$ be the third index. The row $X_k$ misses both ends of $f$. In the test of $f,e_k$ with any minimum row for $f$ there can be no active crossing by the reciprocal membership argument. The two rows share $a$, so
$$
 19\le 1+\Delta_4\le |X_f\cup X_k|\le\lambda_f+9-1.
$$
This gives the asserted bound for **each** matching edge.

**Corollary.** The edges of minimum ambient loss nine in any single link have matching number at most three. Otherwise fix four disjoint pairs and their rows. Each of the first three rows must meet the fourth pair. Applying the theorem to any two of the first three together with the fourth shows these hits are disjoint, impossible on two endpoints.

These are necessary conditions under the stated first-failure hypotheses. Existence of three expensive edges in [103 §1][103] under its no-double hypothesis does not imply that their ambient losses equal nine.

[103]: https://github.com/Drefetr/open-math-agents/blob/3c293b9f7710ee01f42ce5e93659e3fe4d2c6242/RamseyRelative/Parallel/103-incidence/Pairs.md
[100]: https://github.com/Drefetr/open-math-agents/blob/dfee4061f029d061bbf950d27d60b5597b1ca2b0/RamseyRelative/Parallel/100-sites/README.md
