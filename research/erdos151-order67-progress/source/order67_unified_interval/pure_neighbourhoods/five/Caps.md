# Triangle-free subsets of small order

Let $F(k)$ be the maximum order of a $K_4$-free graph in which every induced triangle-free subgraph has at most $k$ vertices. The following conclusions use no external catalogue. The table records the first pass, before the separate order-19 test.

| $k$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|---|
| $F(k)$ | 0 | 1 | 3 | 4 | 7 | 9 | 12 | 14 | $\le 19$ |

At order 14 and cap seven there must be at least **45 edges**. At order 19 and cap eight every degree must be eight and every neighbourhood must have independence number three. [Nineteen](Nineteen.md) excludes that last case, improving the bound to 18.

**Use with inherited labels.** For any ambient-safe cap $k$ on a region $D$, choose any vertex cover $W$ of the *ambient bare* edges inside $D$. Every triangle-free subset of $D\setminus W$ is ambient-safe. Hence $|D|\le |W|+F(k)$. In particular, one may take one endpoint of each such edge. An induced marked edge that lost all witnesses imposes no new prohibition. The edge count at cap seven applies to the surviving induced graph when its order is 14. The table can be applied after adjoining any safe set and restricting to its common nonneighbours.

## Enumeration through cap seven

Caps zero, one and two follow immediately, since a graph with no triangle-free triple is complete. For the remaining exact entries, compile and run from this directory.

```bash
g++ -std=c++17 -O3 Caps.cpp -o /tmp/check-caps
/tmp/check-caps
```

We enumerate edge-maximal $K_4$-free graphs of cap $k$ at each order. Every graph under consideration can be completed to such a graph on the same vertices, since adding edges cannot enlarge its largest triangle-free vertex subset. In such a completion each nonedge has two adjacent common neighbours. The maximum degree is at most $k$ since every neighbourhood is triangle-free.

Begin with the unique saturated graph on two vertices. In a saturated child of order $n+1$ remove a vertex of minimum degree $d$ with neighbourhood $S$. Here $d\ge2$ since an isolated vertex or a leaf cannot have an adjacent pair of common neighbours with any nonneighbour. Complete the remaining graph to a saturated parent $P$. Every edge added has both ends in $S$, since any nonedge with an end outside $S$ retains its adjacent common pair. Furthermore, each added edge has a common neighbour of its endpoints *in the original child inside* $S$. Indeed the forbidden four-clique on adding that edge to the child must contain the removed vertex, since $P$ remains $K_4$-free.

Thus in reverse we try all sets $S$ and restore the vertex with those neighbours. Inside $P[S]$ branch on deleting an edge of a triangle until no triangle remains. In a branch consistent with the true child, any still undeleted extra edge lies on a triangle with its original common neighbour. Hence branching cannot stop too early. The code records previously skipped edges of the current triangle as retained to partition the branches by the first deleted edge. Neither endpoint may fall below $d$.

The pruning in `extend` has the following justification.

* $d\le\delta(P)+1$ and equality requires every parent minimum-degree vertex to be in $S$.
* Every vertex outside $S$ in the parent must see an edge of $P[S]$. In the child each such vertex uses at least two incidences at positions of $S$ having a neighbour inside $S$. Each such position has at most $k-2$ incidences available outside $S$ and the new vertex. This gives $2(n-d)\le d(k-2)$.
* Every vertex of $S$ of degree $k$ in the parent must lose an edge and hence belongs to a triangle in $P[S]$.

The resulting graph is $K_4$-free since the new neighbourhood is triangle-free. Test all nonedges for an adjacent common pair and reject if `tfbig` finds a triangle-free $(k+1)$-set. This recursion tries every next vertex and may omit future choices that already complete a triangle with selected vertices. Hashes only group candidates. Deduplication requires an explicit bijection preserving adjacency and nonadjacency. The last nonempty order also supplies a witness tested independently by all $(k+1)$-subsets. The counts from order three through the first empty order are

| Cap | Saturated isomorphism classes |
|---|---|
| 3 | 1 1 0 |
| 4 | 1 1 2 1 1 0 |
| 5 | 1 1 2 4 3 4 2 0 |
| 6 | 1 1 2 4 7 7 20 25 17 1 0 |
| 7 | 1 1 2 4 7 13 25 86 226 736 1316 48 0 |

To get the 45-edge floor, `weaken` starts separately at each of the 48 saturated graphs. If deleting an edge breaks the cap, the new triangle-free eight-set contains both endpoints, and further deletions cannot repair the violation. Among the remaining options branch on the first deletion in reverse list order. Stop when even deleting all options cannot improve the best example. Every graph of the specified order and cap has a saturated completion in this list.

## A cover of the link at cap eight

For a vertex $v$, take a largest independent subset $I$ of the triangle-free neighbourhood $L=N(v)$. Delete $v$ and $J=L\setminus I$. Every triangle-free set left can be enlarged by $v$, so the remainder has cap seven and order at most 14. We have $|J|\le5$ since $|L|\le8$ and six vertices in a triangle-free graph give an independent triple. Thus the order is at most 20. At order 20 each degree would be eight and $|J|=5$. The remaining 14 vertices span at most $80-8-35+6=43$ edges by Mantel on $J$, impossible.

At order 19 we have $|J|\ge4$, so $d(v)\ge7$ for every vertex. Let $s$ be the even number of sevens. If $v$ is a seven then $|I|=3$, $|J|=4$. Write $j$ for the number of sevens in $J$. The 14 remaining vertices give

$$
45\le 76-s/2-7-28+j+e(J)\le 45-s/2+j .
$$

Therefore $s\le8$ and every such $J$ contains at least $s/2$ sevens. Each vertex in the link of a seven extends there to an independent triple. Its degree in the link is at most three, leaving at least three nonneighbours, two of them nonadjacent. Thus every seven has at least $s/2+1$ neighbours among the sevens whenever $s>0$. This excludes $s=2,4$ by the size bound and $K_4$-freeness. For $s=8$, every $J$ consists entirely of sevens. Each link vertex can occur in $J$ by finding an independent triple among the other six. This would give a clique on the eight sevens.

For $s=6$ the graph on the sevens has minimum degree four, so its complement is a matching, necessarily perfect by $K_4$-freeness. In the link of a seven its four seven-neighbours induce a four-cycle. Opposite vertices each have at most one additional neighbour there, so they can be extended to an independent triple using one of the other three link positions. This leaves at most two sevens in $J$, impossible. Hence $s=0$. An eight with an independent four in its link would give $|J|=4$ and at most $76-8-28+4=44$ edges on the remainder. Therefore all links have independence number three.

## Extending a fourteen-set with no inherited bare pair

**Extension theorem.** Let Z have ambient-safe cap seven, and let D be any fourteen vertices of Z with no ambient bare pair. Then |Z|≤15. If z belongs to Z outside D, it has exactly four neighbours in D, all four contacts bare.

Run the same executable. The routine `extensions` goes through all subgraphs of the 48 terminal graphs that retain the cap, up to the repetitions from different parents. This uses the same branching as `weaken` without the edge-count cutoff. There are 215 visits. For each D enumerate all possible sets S of neighbours in D of an additional vertex. These lie among vertices of degree at most six in D since each degree inside Z is at most seven. Require |S|≤7, the link on S triangle-free, and no triangle-free seven in D outside S. This leaves 67 visits with at least one candidate set.

The bare spokes must end at vertices isolated within S. Try every subset of these as the bare ends. A triangle-free seven avoiding these ends is compatible with the additional vertex unless two members form a triangle with it. Test by `tfbig` starting with that vertex selected. In order of zero through seven bare spokes the surviving counts are 0,0,0,0,3,0,0,0. Each surviving set has size four, as checked directly. These tests allow marked edges with external triangle witnesses.

For two additional vertices, test all pairs of candidate neighbourhoods, including equal ones. A common position must have degree at most five inside D. For disjoint neighbourhoods allow an arbitrary edge between the two additional vertices. Otherwise the edge between them cannot be bare. A triangle-free six missing both neighbourhoods then gives an ambient-safe eight with them. There are zero surviving pairs.

## Consequences for every family of six

Write A for the active support, a for its order, and B for an upper bound on the total number of bare pairs in A. For **every** safe exterior six T let D be the active vertices with no neighbour in T. Then

    |D| ≤ 14 + max(0,B−1).

For B=0 use the cap-seven bound. If D has one bare pair and at least 15 vertices, omit one endpoint to obtain fourteen without a bare pair. The omitted vertex cannot have the four required bare neighbours. With more bare pairs, delete one endpoint of each except one chosen pair, always keeping both endpoints of that pair. This reduces to the preceding case. One can use the actual number of surviving bare pairs in place of B.

In particular any six independent pure roots reach **at least 9, 10, 10** distinct active vertices when a=24 and E=20,22,24 respectively. Here B≤(24−E)/2 by [Boundary24](../../inactive_recurrence/Boundary24.md). This includes H=43. If the full residual has order at least 16, it has no bare-free fourteen. For every active subset D of that residual the bound then sharpens to |D|≤13+τ, where τ is the minimum size of a vertex cover of the inherited bare edges in D.

## Additional rigidity at order 18

Every $K_4$-free graph on 18 vertices of triangle-free cap eight has minimum degree at least seven, even after removing all edges belonging to no triangle. Thus at least 63 edges occur in triangles in this graph. At degree seven its link has independence number three, and at degree eight its link has independence number at most four.

For this argument remove edges belonging to no triangle, which preserves *every* triangle-free set. Consider any vertex $v$, with $I,J$ as in the link-cover argument above. We have $|J|\ge3$. Suppose $|J|=3$ and write $D=G-(J\cup\{v\})$, of order 14 and cap seven. Every vertex $i$ of $I$ has a neighbour in $J$ since $vi$ belongs to a triangle. Thus $d_D(i)\le6$. The set $I$ has size at most four since an independent five in $D$ leaves nine vertices, containing an independent triple by $R(3,4)=9$, so the two independent sets together violate cap seven. For this small Ramsey bound, a triangle-free graph on nine vertices has either four neighbours of a vertex, a vertex of degree at most two with six nonneighbours, or would be cubic on odd order.

The routine `extensions` exhausts the cap-seven spanning subgraphs of the 48 saturated graphs by the same deletion recursion as `weaken`, without a bound on the number of deletions. Each of the 215 visits has at most one vertex of degree at most five. This rules out degree five at $v$, since then the link would be a five-cycle (triangle-free with independence two), leaving both vertices of $I$ of degree at most five in $D$. Lower degrees have $|J|\le2$.

For each remaining $I$ the routine `solve18` tests necessary conditions on the three rows $S_j=N(j)\cap D$ for $j\in J$.

* The set $S_j$ is triangle-free and has size at most seven since $j$ also sees $v$. It meets $I$ by maximality of $I$.
* For every triangle-free seven-set $Q$ in $D$, either $Q$ meets $S_j\cap I$ or $Q\cap S_j$ contains an edge. Otherwise $Q\cup\{v,j\}$ is triangle-free.
* No two rows can share a vertex of degree seven in $D$ or a vertex of $I$ of degree six in $D$, by the degree cap eight.

There are 270 candidate independent sets and 682 single rows in total, but no compatible pair even allowing repetition. This excludes $|J|=3$. Thus $|J|\ge4$, forcing the claimed degrees and independence bounds. Restoring the removed edges cannot decrease degrees. If a vertex gains a neighbour, its new link gains at most one in independence number per added neighbour, so the bounds persist.

## First residual bound when eighteen vertices have no bare pairs

**If Z has ambient-safe cap eight and contains eighteen vertices D with no bare pairs then |Z|≤20.** Let r=|Z|−18. Every y in Z outside D has at least four neighbours in D. In fact remove from D all its neighbours except an independent subset of its marked neighbours. Every triangle-free subset remaining extends safely by y. Hence the remainder has triangle-free cap seven, giving at least four removals.

Suppose r≥3. With M edges in D, the order-18 rigidity gives 63≤M, and at least 4r incidences out of D cost 4r≤144−2M. Thus M≤66. Four removals leave fourteen vertices and hence at least 45 edges. The removed vertices have degree at least seven in D and span at most five edges, which would give M≥45+28−5=68. Thus every y requires at least five removals, yielding M≤64.

A y with five contacts would have all five bare and independent. Removing them leaves at most 64−35=29 edges on thirteen vertices at cap seven, contradicting the minimum 30. This minimum is checked by `weaken` at order thirteen. Now every y has at least six contacts. Equality is forced throughout, with r=3, M=63 and six contacts each. The marked contacts of y form a clique since two nonadjacent ones could both be retained. It has size at most two by four-clique exclusion. If nonempty, retain one and the remaining five are independent, again contradicting the order-thirteen minimum. Otherwise there are six independent contacts. The other twelve vertices contain an independent triple by the nine-vertex Ramsey bound. Together they give a triangle-free nine in D.

## Residual order at cap six

At ambient-safe cap six a set of twelve vertices without bare pairs **cannot have even one additional residual vertex**. The same single-extension test as at cap seven applies with twelve base vertices and every triangle-free six-set required to be hit. No candidate choice of bare spokes survives. The minimum edge count on twelve at triangle-free cap six is 30 by the same deletion procedure. In particular if there are at most B inherited bare edges in a region of safe cap six, its order is at most 12+max(0,B−1), by the one-edge argument used at cap seven.

## Excluding two extra vertices at cap eight

**If an ambient-safe cap-eight region contains a set $D$ of 18 vertices without bare pairs, the entire region has order at most 19.**

Suppose there are two more vertices $y,z$. Put $M=e(D)\ge63$. Each vertex in $D$ has at least seven neighbours in $D$ and at most eight neighbours in the region, since neighbourhoods are ambient-safe. The contact sets $C_y,C_z$ in $D$ are therefore disjoint, with combined size at most $144-2M$. For $w=y,z$ write $C_w=B_w\cup L_w$ for the bare and marked contacts. Every member of $B_w$ is isolated in $C_w$.

Deleting $C_w$ except an independent subset of $L_w$ leaves a graph of triangle-free cap seven in $D$, by adjoining $w$. Hence at least four deletions are required and $M\le68$. Four deletions would leave at least 45 edges on 14 vertices. The four removed positions are in the triangle-free neighbourhood of $w$, so span at most four edges. This forces $M\ge45+28-4=69$. Thus
$$
 |C_w|-\alpha(L_w)\ge5,\qquad M\le67.
$$

There must be a bare contact by [Nineteen.md](Nineteen.md). With just one, say $a$, the set $D-a+w$ has no bare pairs and minimum degree seven. Hence $w$ has eight contacts. The seven neighbours in $D$ of $a$ all miss $w$ and so must have degree eight in $D$. This implies $M\ge67$, but $8+5\le144-2M$ would fail. Thus each $B_w$ has size at least two.

At contact count five, six, seven or eight the minimum possible independence number of $C_w$ is respectively at least five, five, four or five. Indeed $\alpha(C_w)=|B_w|+\alpha(L_w)$. At five contacts all are bare. At six the marked part is a clique of size at most two. At seven it has independence at most two and is triangle-free, so has order at most five. At eight it has order at most six, with independence at least three at order six. Since independent subsets of the two contact sets together induce a triangle-free graph, their sizes sum to at most eight. Thus both contact sets have order seven, each with two bare positions and a marked five-cycle. This uses that a triangle-free graph of order five and independence two is a five-cycle. We have $M\le65$.

Let $K=D\setminus C_y$. For any nonadjacent $u,v$ on the cycle $L_y$, put $F=K\cup\{u,v\}$. It has triangle-free cap seven by adjoining $y$. Each contact has degree seven in $D$. The five deleted positions have just one edge, so $e(F)=M-35+1\le31$. Both $u,v$ have degree five in $F$. Also
$$
 \alpha(F\setminus B_z)\le3.
$$
Indeed four independent vertices there could be joined to four independent vertices among the five deleted positions, and then to $z$. No deleted position sees $z$ and the first four are independent, so this gives a safe nine.

In `visit20` enumerate the 13-vertex cap-seven graphs having at most 31 edges, using the same recursion as `weaken` with a fixed cutoff. This gives 65 visits. There are 600 choices of a five-cycle plus two isolates $C_z$ meeting the independence test above, and 4,200 choices including the pair $u,v$ outside those seven vertices. Let $x$ be the common cycle neighbour of $u,v$ in $L_y$. Its neighbours $P$ in $K$ are a triangle-free five-set. Since $x$ occurs in another such retained pair, $K+x$ has triangle-free cap seven and $(K+x)\setminus B_z$ has independence at most three. Thus $P$ meets every independent triple in $K\setminus B_z$ and sees an edge within every triangle-free seven-set of $K$, including $C_z$. There are 8,400 choices left. In every one, either $P\cap N(u)$ or $P\cap N(v)$ contains an edge, impossible by $K_4$-freeness of the corresponding edge $xu$ or $xv$.
