# Connectivity through common triangle tips

**Theorem.** Put $\delta=M(C)-M(C-1)$. In one minimum-marked first failure, keep the original bare edges. For each edge $e$ introduce a separate node joined to all its tips (vertices completing a triangle on $e$). Use no other edges. Between any two original vertices not joined by a bare edge there are at least $\delta-1$ internally vertex-disjoint paths in this network. In particular these paths cannot share an edge node.

This bound tolerates physical deletion of a point, destroying also every node indexed by an edge incident to it. Every ordinary minimum separator attaining the bound uses only original points. It isolates an original bare pair from a smaller extremizer. Each restored point must support two disjoint selected edges there and must have an odd cycle in its neighbourhood there.

## 1. An intrinsic split

Let $G$ be the original four-clique-free graph. A safe set avoids its triangles and bare edges. After omitting $Z$ split the rest into nonempty $A,B$. Use these two tests.

* No original bare edge crosses.
* No edge inside either side has both a tip on that side and a tip across the split, all surviving.

Then **every** intrinsically safe set in $G[A]$ combines with **every** intrinsically safe set in $G[B]$ to give an originally safe set. A crossing triangle would select an internal edge. Its selection requires a tip in its own induced graph, while the third point of the triangle is a tip across the split. This proves the claim. Conversely if the second test fails the internal pair and the opposite singleton already violate combination. A crossing bare edge also gives a violation.

It matters here that the internal tip need only exist. It need not be selected. It also matters that we ignore a split tip list on an edge whose own ends lie on opposite sides. After physical deletions keep only **original** bare edges for the first test.

## 2. Price and equality

Use [smaller-cap comparison](StructuralGuide.md) and the [ordinary merge and jump bounds](CrossingErasures.md#6-rigidity-at-partition-gap-one). The order is $M(C)+1$ and the inherited range has $C\ge13$. The two intrinsic ranks sum to at most $C$. Allocate slack up to $C$ and order the allowances $1\le a\le b$, naming the corresponding sides $A,B$. Thus
$$
 |Z|\ge M(C)+1-M(a)-M(b)\ge\delta-1.                         \tag{1}
$$
For $a=1$ use $M(1)=2$. For $a\ge2$ we have the stronger price $\delta$, since
$$
 M(C-1)\ge M(a-1)+M(b)+a\ge M(a)+M(b)-1.
$$
At $\delta-1$ the orders must be $2,M(C-1)$ with intrinsic ranks $1,C-1$. The two small vertices $x,y$ are adjacent. For a split satisfying only the two tests we need no stronger assertion.

If in addition **no** surviving edge, even a crossing one, has tips on opposite shores, $xy$ must be originally bare. Otherwise move $y$ to the large shore. No original bare edge now crosses, and the only way a surviving edge could have tips on both new shores is to have both $x,y$ as tips. Their adjacency precludes this by four-clique exclusion. This would give a singleton shore at equality, impossible.

## 3. Allow failures at whole edge nodes

Remove original points $Z$ and a set $F$ of edge nodes, allowing all nodes incident in their index to $Z$ to disappear free of charge. Suppose the remaining original points split as $A,B$ with no crossing bare edge and no remaining node having tips on both sides. This includes ordinary network cuts. Then
$$
                    |Z|+|F|\ge\delta-1.                          \tag{2}
$$
At equality $F=\varnothing$.

Indeed cover the edges of $F$ internal to each shore by deleting endpoints there. One prescribed vertex per shore may be kept. The two tests now hold, so (1) gives the preliminary bound $\delta-1$. At that preliminary equality every charged edge must be internal and the charged edges must be a matching. Otherwise ignore an irrelevant node or cover two incident edges by their common point, leaving another point of that shore and saving a deletion.

Choose one endpoint per charged edge. All such choices give the same two residual sizes, with the smaller equal to two. Every charged node has now physically disappeared, so the stronger conclusion of section 2 applies. If a charged edge lies on the small side, flipping its choice makes the other surviving point originally bare-adjacent to both ends. This is impossible since the ends are adjacent.

If a charged edge lies on the large side, restore its deleted endpoint. Of the two small points keep just one that is not a tip of that edge. Such a point exists since they are adjacent. The cost is unchanged. No bare edge crosses and the only charged node that could reappear cannot have a tip on the singleton shore. All other surviving nodes were already subject to the original split before the cover. This again contradicts (1) with its equality condition.

Apply vertex Menger to the ordinary network. The paths cannot share an edge node, but endpoints indexing different nodes need not be disjoint. For ordinary cuts required to leave at least three original points per shore the price rises to at least $\delta$.

## 4. What a restored point has to do

Here is a general restoration lemma under the two tests in section 1. Take $z\in Z$ and any intrinsically safe set $T$ of $G[B+z]$ containing $z$. It can be combined with **any** intrinsically safe set of $G[A]$ avoiding $N_G(z)$.

Indeed conflicts meeting $z$ and $A$ are excluded by nonadjacency. A crossing triangle using two points of $A$ fails as before. For one using two points of $B$, the selected internal edge needs a tip in $B+z$. A tip in $B$ is excluded by the split, and a tip $z$ would give a selected triangle in $T$. This proof uses the actual intrinsic selection and cannot simply drop the requirement that $z$ be selected.

Now equality in (2) has $F=\varnothing$, $A=\{x,y\}$ an original bare pair and $|B|=M(C-1)$ of intrinsic rank $C-1$. Take any $z\in Z$ (the merge gives $\delta\ge3$). Smaller-cap comparison on $G[B+z]$ supplies an intrinsically safe $C$-set $T$.

* **Every such set misses $z$.** Otherwise one of $x,y$ is nonadjacent to $z$ by bareness, and the lemma adds it.
* Each $p\in\{x,y\}$ must be blocked on $T$ by a triangle with an edge $e_p$ of $T$, as original bare crossings are absent. The edge has no tip in $B$ by the split. Its selection requires support, so $z$ is its unique tip in $B+z$. The two edges are disjoint since $x,y$ have no common neighbour. In particular $z$ is nonadjacent to both ends by four-clique exclusion.

Thus the entire separator is anticomplete to the pair in $G$. Each end has bare degree exactly one. The two selected edges are simultaneous in **each** restored maximum, although their identities may vary. In particular a separator of this size is impossible when every vertex has at least two bare neighbours.

There is a further restriction on the same $z$. In the link $L=G[N_G(z)\cap B]$ distinguish the edges having a tip in $B$ as $D$. There is **no independent set of $L$ covering $D$**. Otherwise enlarge such a set $I$ by all isolated vertices of $L$. Attach a fresh point only to $I$ in $G[B]$. These new edges are bare. By smaller-cap comparison a safe $C$-set must use the fresh point since the old graph is unchanged internally. Its other $C-1$ points avoid $I$. They can take the real $z$ in $G[B+z]$. Indeed all bare neighbours there are isolated in $L$, and a triangle through $z$ needs either a selected edge of $D$ or a pair bare in $G[B]$. This contradicts the first bullet.

In particular $L$ has an odd cycle, since a bipartition would give a cover. The smaller extremizer must contain triangles. The two disjoint forced edges above lie **outside** $D$. Hence the link needs both types of edges, and a triangle-free smaller extremizer cannot realise this separation. This is an obstruction in one induced graph, with no assumption that arbitrary extremizers coincide.

## 5. Scope

For example in a complete tripartite graph with each class of size at least two the ordinary graph can have arbitrarily high connectivity. The network on original points has three components, since all tips of an edge lie in the remaining class. This violates (2) at zero cost. Thus ordinary high connectivity cannot substitute for the theorem. These graphs are controls only.

[Local checks](tip_connectivity.py) verify the combination criterion and the cover operation directly. The Ramsey inequalities are symbolic paper proofs. We have no upper bound forcing a cheap network cut in every first failure.
