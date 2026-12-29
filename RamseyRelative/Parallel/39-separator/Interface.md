# Placing the interface before the merge

Use the standing hypotheses and notation of the [main theorem](README.md). The ranks here refer to genuine hosts. In particular a triangle-hitting subgraph or a particular row is used only when constructed explicitly. The sufficient tests can be used independently.

## 1. A vertex cover and a split at one point

A vertex cover of crossing constraints meets every ambient bare pair and triangle crossing in $U\cup V$. If it consists of $P\subseteq U$ and $Q\subseteq V$, then $P$ hits all $U$ tops or $Q$ hits all $V$ tops. Otherwise two avoiding tops unite. Thus a two-point cover with one point per side pays $s\le m-2$ immediately. For a general mixed cover, apply (3) on the side that is hit. In particular any cover of size two pays $s\le m-2$, and so does a mixed cover of size three. If keeping $Q$ out of the graph as well, we can apply the following construction with $V-Q$ at budget $b$ whenever $P$ hits the $U$ tops.

Suppose $P\subseteq U$ of size $l$ covers all crossings, and put $H=U-P$. Use budgets $r_H=a-1$, $r_V=b$. Write $d=\min(a-1,b)$. For any $x\in P$ discard $P-\{x\}$ temporarily. Construct two $K_4$-free hosts $K_H,K_V$ on $H+x,V+x$, respectively. Use a separate copy of $x$ in each. Impose this condition only on sets containing that point.

> Whenever $I_H+x,I_V+x$ are intrinsically safe in the respective hosts, $I_H\cup I_V\cup\{x\}$ is ambient-safe in $G$.

Also require that sets omitting the point have size at most the respective budgets. Then **at least one** enlarged host is within budget. Otherwise there are sets as in the condition with $|I_H|\ge a-1$, $|I_V|\ge b$, yielding at least $C+1$ points. Use the successful host and the unaugmented other block. The gain of one before matching proves comparison for
$$
                        s+l-1\le d+1.                              \tag{6}
$$
This uses [the strengthened merge](Balanced.md) at $(a-1,b)$, after replacing both inputs by extremal graphs. If both budgets are below three the full host is already signed by §2. For a mixed cover as above charge $|Q|$ additionally on the left. For $l=3$ condition (6) covers the target. It also covers $l=4$ when the cover lies on the larger of two unequal-rank sides.

Here are ways to certify the condition. All statements have a version exchanging the blocks.

**One independent row.** In just one of $X=H,V$, find a triangle-free graph on $X$ whose independent sets are ambient-safe and in which $L_X=N_G(x)\cap X$ is independent. Add $x$ adjacent exactly to $L_X$. Take the unchanged induced host on the other side with $x$. The first row is bare, so a set using $x$ on this side avoids all its original neighbours. Mixed triangles through $x$ are impossible, and there are no crossing constraints avoiding $x$. The same proof works with a $K_4$-free host in place of the triangle-free graph if all its safe sets are ambient-safe and the row is independent. In particular $G[X]$ itself works when the row has no internal edge. Among others this handles a cover vertex with only bare contacts on one side.

**Splitting the link.** Let $L=G[L_H\cup L_V]$, a triangle-free graph. If each component meeting both blocks is bipartite, choose one shore of each such component. In both induced hosts retain the contacts of $x$ to the chosen shores and to all vertices of unmixed components. Delete its other contacts. In a mixed component the chosen contacts are now bare in the corresponding host, and every link edge there has a chosen endpoint. All original bare contacts are isolated in the link and retained. A set using $x$ therefore creates no forbidden triangle through $x$, even with vertices in both blocks. Other old constraints survive or strengthen, as both hosts only lost edges at $x$. This argument permits arbitrary odd cycles in unmixed components.

One can also test the following sufficient Boolean conditions on a set $B$ of link vertices. For $X=H,V$, write $L[X]$ for the internal link and $F_X$ for its edges with a triangle witness in $G[X]$.

* Include every ambient bare neighbour of $x$ in $H\cup V$, and cover every mixed link edge.
* Inside either block choose no adjacent pair.
* For $wu\in E(L[X])$ and $uv\in F_X$, require $w\in B\Rightarrow v\in B$.

These are clauses of size at most two. Retain the $x$ contacts in each block except those to open neighbours in $L[X]$ of $B\cap X$. Chosen contacts are bare. A lost internal triangle $xuv$ has, say, $u$ removed at $x$. Either $uv$ is now bare or $uv\in F_X$ and $v$ is chosen by the last rule. Thus no such triangle can enter the union. This proves sufficiency without assuming that the clauses can always be satisfied.

## 2. Prescribing one independent row at small rank

**Lemma.** If $\rho(X)\le7$ and $x\notin X$, a graph for the one-independent-row test exists. More generally start with $L_X$ and order the remaining points of $X$. It suffices that each vertex's link on its predecessors is bipartite after deletion of at most one edge.

Colour all edges inside $L_X$ red. This starts with no triangle. At each new vertex $z$, colour its incidences to the earlier neighbours by the two shores of their link after the allowed edge deletion. If the exceptional edge has equal-coloured ends in that shore assignment, flip both shores if necessary so the contacts have the opposite colour to that edge. Thus every triangle splits. Retain all intrinsically bare edges of $G[X]$ and the blue marked edges, **except** omit every internal edge of $L_X$, even one intrinsically bare in $G[X]$. These omissions are ambient-marked via $x$, so no ambient bare edge is lost. Every internal triangle still has a blue edge outside the prescribed red edges. The graph is triangle-free and its independent sets are ambient-safe. This is a direct construction of the old graph, not a row imposed on the output of smaller-cap induction.

For the rank assertion every predecessor neighbourhood is ambient-safe, since a triangle there gives a $K_4$ and every internal edge is marked through $z$. Its link is triangle-free on at most seven points. Here is a proof of the required edge deletion property.

* Without a five-cycle the only nonbipartite possibility is a chordless seven-cycle. A chord would give a triangle or a five-cycle.
* With a five-cycle, label it $0,1,2,3,4$ in order. At most two other points $i,j$ remain. Their cycle neighbours are independent, so two such neighbours span a unique two-edge arc. If $i,j$ are nonadjacent, delete a cycle edge outside both specified arcs. Each additional point can be coloured opposite all its cycle neighbours. This includes a missing point.
* If $ij$ is present their neighbour sets are disjoint. An empty set poses no additional restriction. If both have size two, label them $\{0,2\},\{1,3\}$ by symmetry. Delete $4\,0$ and colour $i,j$ as $1,2$ respectively. If just the first has size two, label it $\{0,2\}$. Delete $3\,4$, putting $1,3,4$ in one class and $0,2$ in the other. If each has one neighbour, break the even arc between the two distinct neighbours. The remaining odd arc gives them opposite colours.

The same greedy proof starting from the empty set gives a full good signing whenever $S(G)\le7$. On the full host one retains all bare edges. This covers the small budgets excluded by the stronger merge. In particular any failure at $s\le m-2$ with a three-point cover in $U$ must have $\rho(H)\ge8$, $b\ge8$ and a mixed nonbipartite link component at **each** of the three points. The Boolean test must fail at each as well.

## 3. More than one point and all near levels

For a block $X$ already certified at budget $r<C$, take a concrete $K_4$-free graph $J$ on it with $S(J)\le r$. For each proposed point $i$ choose an independent row $T_i$ in $J$. Take a triangle-free graph $F$ of proposed points, with disjoint rows along its edges. There is no new triangle. The old markings of $J$ stay fixed and all added edges are bare. The exact condition for this new host to have rank at most $r$ is
$$
 \max\{|A|: A\text{ safe in }J,\ A\cap\bigcup_{i\in I}T_i=\varnothing\}
                 \ \le\ r-|I| \qquad (I\text{ independent in }F).  \tag{7}
$$
Indeed $I$ is exactly the new part of such a safe set. Equivalently each old safe $A$ permits an induced graph of available points of independence at most $r-|A|$. These are ranks using $J$'s markings, even if restriction to the row complement would turn more edges bare. In particular singletons must hit tops and two nonadjacent points must jointly hit **every** near, including nonextendible ones.

For a check using overlaps, suppose the rows are pairwise disjoint and hit every top of $J$ of size $r$. If every safe set of size at least $r-\alpha(F)+1$ lies in such a top, (7) follows. A violation with new part $I$ would extend its old part to a top meeting these $|I|$ rows in distinct additional points, which is impossible. No extendibility assumption is needed for smaller old sets. One may use (7) directly instead.

For example, in §1 take $l-1$ cover points for which split rows on $H,V$ are independent in the induced old hosts, include all ambient bare contacts and cover every edge of the corresponding link by a selected endpoint. A selected contact becomes bare. Each point succeeds on at least one side by the union argument. Assign it to such a side. If on each side the assigned rows satisfy (7), the gain is $l-1$ and $s\le d$ suffices by the strengthened merge (or §2 for small budgets). This holds in particular under the disjointness and extendibility test just proved. If only two points are assigned to a side with disjoint winning rows, join them by an edge and no near test is needed.

A different two-point gain uses just **one** cover point with no ambient bare neighbours in $H\cup V$ and with bipartite entire link. Use the two complementary shores in two separate applications of the union argument. If the successes are on opposite sides, insert one copy on each. If on the same side, insert two copies joined by a bare edge, using the two disjoint winning rows. The gain is two in either case and the condition becomes $s+l-2\le d+1$ by the same merge. Thus a four-point cover with such a point pays the target even for equal ranks.

### An additional test in the five-constraint case

Suppose that on a block of rank $r$ the five representatives from [the five-point argument](Balanced.md#4-balanced-separators) have all triples safe and every top uses at least three. If some triple contains two nonadjacent points with no common neighbour in the block after deleting the other two representatives, one can instead **drop rank at cost two**. Add the missing bare edge to that pair after deleting the other two representatives. No triangle is created, and every surviving top needed all three points. This directly bounds $c_X$ by two in that block. The full five-constraint comparison in [Balanced](Balanced.md) no longer needs this extra test.

For another sufficient test retain any three representatives and complete their triangle. Require that no other surviving vertex sees all three, that for each added pair its exterior common neighbours form an independent set, and that both spokes to every such common neighbour were already ambient-marked. The first two conditions exclude a new $K_4$ with three or two representatives respectively. All old edges among representatives were ambient-marked. Thus no ambient bare pair becomes marked, and the triangle forbids every surviving top. This pays the same drop, without asking a smaller-cap comparison to preserve a single edge.

## 4. Repeated splits, overlap and transfers

The following is a way to optimize the tests without tying the final labels to the host. Use any finite collection of proved inputs $(n_i,r_i)$, with $0<r_i<C$, each giving a triangle-free graph of order at least $n_i$ at budget $r_i$. Include arbitrary induced restrictions with their intrinsic or ambient upper ranks, the hosts certified above by induction, and any actual signed restrictions with their independent ranks. Include every desired placement of points from $D$ or from the interface. For instance, moving a point into a block at unchanged budget is valid if the enlarged induced graph has that rank bound. A bare independent row hitting every top is another way to certify it. It is permissible to use different constructions or copies of the same restriction at several leaves.

Initialize $B(0)=0$. At $1\le c\le C$ take the largest of the following available values and call it $B(c)$.

* $2c$, all $n_i+2(c-r_i)$ with $r_i\le c$, and $B(c-1)+2$.
* $B(p)+B(q)+p$ for $1\le p\le q$, $p+q=c$.
* $B(p)+B(q)+p+4j$ for $1\le p\le q$, $q\ge2$, $j\ge1$, $p+q+j=c$.
* $B(p)+B(q)+p+1+4j$ for $1\le p\le q$, $q\ge3$, $j\ge0$, $p+q+j=c$.

This is the ordinary recursion of [Live](../../Traces/Live.md) with the extra options (2a) and (B+). For (B+) replace the padded inputs by edge-minimal extremal graphs at their respective budgets before applying the construction. It optimizes over binary trees of these operations, including padding before any merge. Inductively take fresh disjoint copies, pad to exact ranks before matching and restrict only at the end. A rank below its budget always allows the stated lower order. This proves $M(c)\ge B(c)$ without transferring any prescribed boundary. In particular two restrictions $A,B$ of budgets $p\le q$ with $p+q=C-1$ and $q\ge2$ pay the full comparison whenever
$$
      |A\cap B|+p+4\ge |V(G)\setminus(A\cup B)|.
$$
For $q\ge3$ one may increase the left side by one by (B+). The repeated points are fresh copies. One can also release several rank units within a block by repeated deletions and put the budget into a separate leaf as in [Credit §§1–3](../../Folding/Credit.md). Every first failure must fail all these tests for every certified placement.
