# Local pairs for simultaneous returns

**Result.** A vertex whose remaining neighbourhood is bipartite can sometimes pay for two sites. Each such vertex uses its own two shores. The vertices being replaced may be adjacent, and the union of their neighbourhoods can have arbitrarily high chromatic number. For a safe return of size $a$ the resulting necessary order bound in one first failure is
$$
                   a+|X|-|D|\ \ge\ \Delta_a(C)+1.                  \tag{1}
$$
Here $X$ is a common deletion and $D$ is the set of doubled vertices. There is also a same-order test with no return. The key is one edge between two local pairs which deals with **every** common exterior tip at once.

## 1. What must still be forbidden

Use a four-clique-free graph $G$ of safe rank $C$. A safe set avoids bare edges and triangles. Fix an originally safe $A$ of size $a$ and delete an additional set $X$ disjoint from $A$. Set $W=V(G)-(A\cup X)$. Require each singleton in $W$ to be safe with $A$. On $W$ define mandatory edges $B$ to be the originally bare edges and the edges with a tip in $A$. Then $T\subseteq W$ can take $A$ in $G$ exactly when it contains no edge of $B$ and no triangle. In particular this definition retains the original tips even when $A$ contains adjacent vertices.

Choose $D\subseteq U\subseteq W$, put $P=W-U$, and assume the following.

1. $G[U]$ is triangle-free. No edge of $B$ touches $D$.
2. Every edge of $B$ inside $P$ is bare in $G[P]$.
3. For each $u\in U$ properly two-colour the link $G[N_G(u)\cap W]$ by a function $c_u$ with bits 0 and 1. For $uy\in B$ with $u\in U,y\in P$, require $c_u(y)=0$. For $uv\in B$ within $U$ require $c_u(v)=0$ or $c_v(u)=0$.

These are just parity constraints, pins and binary clauses for fixed sets. After bipartition there is one flip per component, including isolates, so the remaining test is 2-SAT. Any extra tip in $X$ costs nothing further. A neighbour in $U$ is included in the link test even though it will be replaced.

## 2. The construction

Retain $G[P]$. Give each $u\in D$ two adjacent sites $u_0,u_1$ and each $u\in U-D$ only $u_0$. Connect $u_i$ to exactly the neighbours $y\in P$ of $u$ with $c_u(y)=i$. For each edge $uv$ inside $U$ do the following.

* If $uv$ is mandatory, join the two single sites.
* Otherwise join $u_{c_u(v)}$ to $v_{c_v(u)}$ if both sites exist.

Call the result $F$. **Every new edge is bare.** Each site has an independent row, and two sites of one vertex have disjoint rows. For a common old neighbour $y\in P$ of $u,v$, proper colouring gives
$$
                 c_u(y)=1-c_u(v),\qquad c_v(y)=1-c_v(u).             \tag{2}
$$
Thus the sites joined across a nonmandatory edge both miss $y$. For a mandatory edge at least one of the single sites misses it by the binary clause. This excludes all triangles using old points and sites. Within the sites there is at most one edge between any two classes, and the class graph is triangle-free. This proves the claim and hence four-clique-freeness. The marks are exactly those of $G[P]$.

Project each selected site to its original vertex. A safe set in $F$ projects injectively, since the two sites of one vertex are joined by a bare edge. It avoids mandatory pairs by conditions 1-3 and the construction. A triangle wholly in $P$ is still forbidden. A triangle with one vertex $u$ in $U$ has its other two points oppositely coloured at $u$, so a selected site forbids one of them. In a triangle $uvy$ with $u,v\in U$ and $y\in P$, selecting $y$ leaves only the possible sites indexed by $c_u(v)$ and $c_v(u)$, by (2). If both exist they are adjacent. There are no further triangles to check.

Consequently **every** safe selection of $F$ returns $A$ after projection, and
$$
             |F|=|G|-a-|X|+|D|,\qquad s(F)\le C-a.                 \tag{3}
$$
The projections need not be safe in $G[W]$. They are safe with $A$ in the original graph, which is the required comparison.

## 3. Ramsey order and the obstruction

Use the [first-failure hypotheses](StructuralGuide.md), with $|G|=M(C)+1$ and $\Delta_a(C)=M(C)-M(C-a)$. For $a>0$ smaller-cap comparison applied to (3) proves (1). For $a=0$ the same inequality holds if $X\cup U$ touches a mark. Otherwise a violation in this latter setting would give at least the original order with strictly fewer marks. Restrict excess order by induced deletion. The argument uses no fixed cap.

**After any deletion.** With $A$ empty, let $E_X$ consist of vertices outside $X$ with every original bare neighbour in $X$ and bipartite link in $G-X$. Any triangle-free subset of $E_X$ can be doubled in its entirety. Thus if $X$ touches a mark, every such subset has size at most $|X|-1$. The same conclusion holds for subsets touching a mark without the assumption on $X$. In particular, when $X$ touches a mark and $1\le |X|\le C$,
$$
              |E_X|\le M(|X|-1),\qquad
              |N_G(v)\cap E_X|\le |X|-1\quad(v\in V(G)).
$$
The first follows by smaller-cap comparison on $G[E_X]$, since every intrinsically safe set is triangle-free. The second uses four-clique-freeness. More generally for $a=0$, $U=D$, the output rank is bounded by the largest originally safe size outside $X$. Thus $|X|\le\Delta_d(C)+|D|$ forces an originally safe $(C-d+1)$-set avoiding $X$ for $1\le d\le C$, even when some selected pairs have lost their tips in $G-X$.

**For a fixed nonempty return.** There is an exact screening rule for the all-double version. Define $E$ in $W$ by bipartite links there and no incident mandatory edge. Let $L$ be the set of all tips in $W$ of edges of $B$. Then one needs precisely
$$
                L\subseteq D\subseteq E,\qquad G[D]\text{ triangle-free}.
$$
Indeed mandatory endpoints cannot be doubled, so every tip of their edges must leave $P$. The converse follows from the construction. If $L$ is triangle-free and lies in $E$, put $b=a+|X|-\Delta_a(C)-1$. Necessarily $|L|\le b$. Every induced triangle-free extension of $L$ inside $E$ has size at most $b$. For instance, if $R$ consists of the vertices of $E-L$ anticomplete to $L$, then $|R|\le M(b-|L|)$ whenever $0\le b-|L|<C$. This follows by adjoining any intrinsic safe subset of $G[R]$ to $L$.

At the [tight universal return](TightBoundary.md) with $X$ the whole deleted boundary, $b=0$ and $L$ is empty. Thus every old vertex either has a mandatory neighbour or has a nonbipartite old link. More importantly the new test can start **before** the boundary is fully deleted. Removing a tip by doubling it can both clear a mandatory edge and gain a vertex. Single sites allow mandatory endpoints into the construction as well, subject to the pins.

## 4. Exact criterion when all replaced vertices are doubled

There is a sharper version for $D=U$. Fix $A,X,U$ and the singleton condition. Keep $G[P]$ unchanged, install an adjacent pair per label, allow arbitrary site contacts, and require that all new edges be bare and **every safe selection** project safely with $A$. The following conditions are necessary and sufficient in this class.

* $G[U]$ is triangle-free, mandatory edges avoid $U$, and mandatory edges on $P$ are bare in $G[P]$.
* For each $u$ form an active set $S_u\subseteq P$. Include both endpoints of each edge within $N_G(u)\cap P$ having a tip in $P$. Also include $Y_{uv}=N_G(u)\cap N_G(v)\cap P$ for every neighbour $v\in U$.
* Two-colour $G[S_u]$ properly, requiring each $Y_{uv}$ to be monochromatic. This is ordinary bipartiteness after identifying the equality classes, rejecting loops. It is tested separately for each $u$.

**Necessity.** A triangle among the labels would give six sites inducing a triangle-free graph. It has an independent triple (at a vertex take three neighbours, or find a nonedge among three nonneighbours). The pair edges force three distinct labels, impossible. A mandatory edge incident to a doubled vertex cannot be enforced. To a single old point it would need both contacts, and between two pairs it would need all four. Either creates a triangle. A mandatory old pair with an old tip is safe as a pair and also fails.

A point $y$ can touch at most one site of $u$. If $yz$ in the link has a tip in $P$, the pair $yz$ is selectable. Both sites must be blocked, so $y,z$ touch opposite sites. For $y\in Y_{uv}$, at least one site of each pair misses $y$. Between the pairs the edges form a matching, since the two sites of each pair are adjacent. Every possible choice of two missing sites, one per pair, must be joined to prevent selecting them with $y$. Hence exactly one site on each side misses $y$, and those two are joined. If another common tip gave a different joining edge, it would be disjoint from the first by the matching condition. But then its two ends both see $y$, giving a forbidden triangle. This proves the equality constraints. Adjacent active points cannot touch the same site, giving the required proper colouring.

**Sufficiency.** Use just the active contacts, joined to the site of their colour. For each nonempty $Y_{uv}$ join the two missing sites identified above. The proof of section 2 applies. An omitted edge of the link with both ends in $P$ and no tip in $P$ is already bare in the output. No external triangle has to be checked on that pair. This proves exactness even though arbitrary extra contacts were permitted.

In particular the all-double screening rule in section 3 describes the full-link construction. For the exact version one must still include all residual tips of mandatory pairs, but inactive link vertices may be ignored. The parity obstruction depends on the actual common choice of $U$.

## 5. Optimizing the deletion and the pairs together

Fix a partition $A,X_0,Y,P$, with $a>0$, the singleton condition on $Y\cup P$, and every mandatory edge of $P$ bare in $G[P]$. For each label in $Y$ either delete it or double it. Thus $U=D\subseteq Y$ and $X=X_0\cup(Y-D)$. The exterior $P$ is **fixed** for all choices. Record the following obstruction supports on $Y$.

* A singleton for each label with a mandatory edge to $P$, a pair for each mandatory edge in $Y$, and a triple for each triangle in $Y$.
* At a label $u$, use the parity constraints of section 4 with all labels present. An active point has as possible reasons an old edge with a tip in $P$ (no extra label needed), or membership in $Y_{uv}$ (requires $v$). For every inconsistent parity cycle record $u$, all labels $v$ used by equality edges, and one activating reason for each point on the cycle. Include all choices. Here an inequality has bit one, an equality bit zero, and inconsistency means odd bit sum. Parallel constraints are allowed.

Call the resulting hypergraph $\mathcal B$. A parity system is consistent precisely when there is no such cycle, by assigning bits along a spanning forest and testing every other edge. A support contained in $D$ still witnesses failure there. Conversely a residual failure gives one of the listed supports inside $D$, since $P$ never changes. Therefore the exact maximum number doubled is $|Y|-\tau(\mathcal B)$. In particular the best **net deletion bill including the return** in this class satisfies
$$
          a+|X_0|-|Y|+2\tau(\mathcal B)\ \ge\ \Delta_a(C)+1.         \tag{4}
$$
This uses the same physical deletion for every parity test. The factor two comes from switching a label from zero output points to two.

**A canonical test at every vertex.** Take $A=\{r\}$ and let $X_0$ be its original bare neighbours. Let $Y$ consist of all tips other than $r$ of edges inside $N_G(r)$. None is adjacent to $r$, by four-clique-freeness. Thus the partition is valid with all remaining points in $P$. The edges of $P$ with tip $r$ have lost every tip, and originally bare edges stay bare. Writing $b_r=|X_0|$ gives
$$
                2\tau(\mathcal B)\ge |Y|+\Delta_1(C)-b_r.
$$
Even if every vertex is marked and $G$ has no bare edges, this applies with $b_r=0$ and only triangles and parity cycles on the list. In that case more than half the labels must be deleted in this construction. For example if $Y$ is independent and there are no bare edges, all activating reasons are old and there are no equality edges. At least $(|Y|+\Delta_1(C))/2$ different labels must have a nonbipartite active graph, regardless of overlap between those graphs in $P$.

### Paying for exterior vertices once

There is an unrestricted mixed version. Prescribe only a safe $A$ with $a>0$ and a partition of its complement into prospective labels $Y$ and exterior $P$. Any of these points may be deleted. Give a label weight two and an exterior point weight one. Work with the following supports.

* Include each singleton failing the test with $A$, every mandatory pair meeting $Y$, every triangle in $Y$, and every triangle in $P$ containing a mandatory pair.
* In each parity record above include the actual cycle vertices in $P$. For an activation by an old edge include its two ends **and one specified supporting tip in $P$**. For activation or equality through $Y_{uv}$ include $v$ as before. Use every choice of support.

Let $\lambda_A(Y,P)$ be the minimum weight hitting all these supports. A surviving certificate is still an obstruction since its witnesses are present. Every residual obstruction uses only surviving vertices and has such a certificate. In particular removing the last exterior tip can switch off an activation. One must keep all alternative tip choices in the list. The exact maximum output order in the paired projection class, allowing any choice of roles, is therefore
$$
              \max_{Y\sqcup P=V(G)-A}
                  \big(2|Y|+|P|-\lambda_A(Y,P)\big).
$$
Indeed $2|Y|+|P|$ is the order before paying for deletions. For every partition in a first failure this gives
$$
                   \lambda_A(Y,P)\ge |Y|+\Delta_a(C)+1-a.          \tag{5}
$$
In the canonical singleton test put the bare neighbours in $P$. They are compulsory deletions of total cost $b_r$. The remaining lower bound $|Y|+\Delta_1(C)-b_r$ now applies even to a mixed cover. One exterior point can discharge activations at arbitrarily many labels.

## 6. An all-marked separation

Start with any triangle-free graph $J$ without isolates with $t$ edges. For each edge $e=yz$ add two nonadjacent tips $u_e,w_e$ seeing both endpoints. Add a fresh edge $p_eq_e$ with exactly two tips $u_e,r_e$. Use no other edges. Every vertex and every edge is marked. The graph is four-clique-free.

Return $A=\{r_e\}$ (one per edge) and take $X$ empty. The mandatory edges are precisely $p_eq_e$ and their residual tips are exactly $D=U=\{u_e\}$. Each link at a doubled point consists of two disjoint edges. The union of the link vertices contains $J$. When $J$ has an odd cycle, two disjoint **common** independent rows cannot both meet the surviving demands $yz$ at all labels. Each such pair is still selectable with its tip $w_e$ outside the selection, and the two common rows would have to bipartition $J$. This separates the local construction from that common forcing test. The [common shores construction](ForcedShores.md#4-a-graph-criterion-for-replacing-a-whole-set-twice) allows other openings.

For unbounded chromatic number start at a five-cycle and repeatedly add an independent copy of the vertices, joining each copy to the old neighbours of its original, plus one point joined to all copies. This preserves triangle-freeness. If the enlarged graph used only the original chromatic number of colours, recolour every original vertex of the last point's colour by its copy's colour. This properly colours the old graph with fewer colours, impossible.

An ordinary universal return of this fixed $A$ needs $t$ additional deletions, hitting each disjoint triple $p_eq_eu_e$. These hits suffice by deleting the $u_e$. The local pairs instead recover $t$ vertices with no additional deletion. The difference in output orders is $2t$.

For clarity the original rank is $4t+\alpha(J)$. Given selected old points $S\subseteq V(J)$, the tips $u_e,w_e$ are both forbidden on every induced edge of $S$, and at most two of $p_e,q_e,r_e$ can be selected for each $e$. This gives at most $4t+|S|-2|E(J[S])|$, bounded by the claim by deleting one endpoint per induced edge. An independent maximum of $J$, both tips per edge and $p_e,r_e$ attain it. The output rank is exactly $3t+\alpha(J)$ by (3) and the following selection. Take the same maximum of $J$ and all $w_e$. For each $e$ take a site missing the selected endpoint of $e$ (either site when there is none), then take whichever of $p_e,q_e$ misses that site. The control has small order relative to its rank and makes no claim of first failure.

[Checks](local_pairs.py) test the graph projection, adjacent labels, pins and controls. This is a paper proof. The remaining problem is to find a deletion and return whose eligible vertices overcome the price, or to exclude the simultaneous link and mandatory-edge obstructions in one first failure.
