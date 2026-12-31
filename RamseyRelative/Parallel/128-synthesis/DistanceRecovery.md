# Maximum order and distances after common deletions

**Result.** If the comparison fails, at the least failing cap one can choose a counterexample of diameter at most three, even with every redundant bare edge removed. More generally delete any $k$ vertices of this one graph. There is a set of at most
$$
                2k\big(2R(3,R(4,k+1))-1\big)
$$
exceptional vertices outside which all distances are at most three **in the remaining graph** for $k\ge1$. This uses simultaneous recovery on disjoint far pairs. Their endpoints need not all be independent for the bound. For one deletion there is also a direct metric conclusion. Any two disjoint far pairs have a pairing across them of total distance at most three.

## 1. Which extremizer

Let $s$ denote intrinsic safe rank, avoiding bare edges and triangles, and define
$$
 L(c)=\max\{|V(H)|: H\text{ is }K_4\text{-free},\ s(H)\le c\}.
$$
This is finite by ordinary Ramsey theory since independent sets are safe. Also $L(c)\ge M(c)$ by triangle-free examples. Suppose $C$ is the least cap with strict inequality. **First maximize order** at cap $C$, then minimize marks at that order, then minimize bare edges. All choices exist. Write $G$ for the result and $e=L(C)-M(C)\ge1$.

This reorders the extremal choices in [the common setup](StructuralGuide.md). We do not assume $e=1$, nor identify $G$ with a minimum-marked graph at order $M(C)+1$. Strict mark descent at unchanged order still contradicts minimality, so every marked erasure has a witness. Every bare edge is essential by the last choice. Reducing the cap by $d>0$ now requires a net loss of at least
$$
                         M(C)-M(C-d)+e
$$
by smaller-cap comparison. No same-cap construction can gain even one vertex, regardless of the mark bill. This last fact drives the argument. Simply saturating with new bare edges would give small diameter but would discard the essential-edge condition.

## 2. One operation in an arbitrary host

In any four-clique-free $H$ choose $x,y$ at distance at least four. Add $xy$ and one new vertex $z$ adjacent precisely to the **old** $N(x)\cup N(y)$. This is the Ramsey gluing operation, now used inside the graph as in [the ordered site construction](CyclicSites.md). The neighbourhoods are disjoint and anticomplete. Their union is triangle-free and all its internal edges already have a tip. Thus no four-clique arises, $xy$ is bare and all old bare edges stay bare.

A safe selection omitting $z$ was originally safe. One using $z$ misses at least one of $x,y$ by bareness. Replace $z$ by a missing endpoint. Its original bare neighbours were excluded by bare contacts at $z$, and every selected pair blocking insertion by a triangle would form a triangle with $z$. This proves that rank cannot increase. In particular every graph attaining $L(c)$ has diameter at most three. The same conclusion follows from [the two-label construction](SafeNeighbourhood.md) at zero slack.

**Distance update.** Let $p,q$ be disjoint from $x,y$ and originally at distance at least four. They fall below four precisely when
$$
 \min\{d(p,x)+d(q,y),d(p,y)+d(q,x)\}\le3,                           \tag{1}
$$
using the old metric. A short path using $xy$ must have one old edge on each side. A path via $z$ has length two or three. Replace its two steps through $z$ by steps to the corresponding old endpoints. These endpoints must be opposite, since otherwise there was already a short walk from $p$ to $q$. Conversely take shortest paths to opposite endpoints with sum at most three. Replace the final step at either end by a step to $z$.

In particular one old crossing edge can suffice. A matching of two crossing edges would be too restrictive.

## 3. Simultaneous recovery and the common deletion

Work in **any** host $H$ of rank at most $c$ with slack $k=L(c)-|H|$. This includes $G-X$ with $c=C$ and $k=|X|$, since intrinsic safety implies original safety. It also includes every smaller-cap remainder, now with $L(c)=M(c)$.

Take a matching $\mathcal P$ of pairs at distance at least four in $H$. Form a graph $D$ on the pairs by joining two whenever **any** old edge runs between them. Then
$$
                              \alpha(D)\le k.                         \tag{2}
$$
Indeed operate on every pair of an independent subfamily in turn. No unprocessed endpoint ever gains a neighbour from a previous operation, since it sees neither end of any processed pair. Formula (1) therefore preserves all required distances. Each operation gains one vertex at unchanged rank bound. This proves (2). In particular at slack one even a single failure of (1) among disjoint far pairs would permit two operations.

We bound the degree of $D$ without assuming that the whole graph of endpoints is independent. Fix an endpoint $x$ and consider the other pairs with some endpoint adjacent to $x$. Orient them as $a_i,b_i$ with $a_i$ adjacent to $x$. This choice is unique by distance. There is **no** edge $a_i b_j$ for different indices, since $b_j,a_i,x,a_j$ would be a path of length three. The graph on the $a_i$ is triangle-free by four-clique exclusion at $x$. The graph on the $b_i$ is four-clique-free.

For $k\ge1$ write $h=R(4,k+1)$ and $B=R(3,h)-1$. If more than $B$ pairs touched $x$, Ramsey on the first shore would give $h$ independent first endpoints. On those indices the second shore gives $k+1$ independent second endpoints. The absent cross edges then contradict (2). Thus $\Delta(D)\le2B$ and greedy colouring gives
$$
                 |\mathcal P|\le k(2B+1).                             \tag{3}
$$
For endpoints unmarked in $H$ one can use $h=R(3,k+1)$ and $B=h-1$ because the first shore is independent and the second triangle-free. More generally for any maximal matching of far pairs its endpoints meet every far pair. This proves the asserted exception bound with $2B+1=2R(3,h)-1$. The exceptional points may still be used inside short paths.

### Two separated regions

Let $A,B'$ have all cross distances at least four. The two shores cannot both have independence number greater than $k$. Match independent subsets across the cut and use (2). In particular at least one side has order at most $R(4,k+1)-1$.

There is a second bound requiring **no** independence in $B'$. If $|B'|>k$, a subset of $A$ at mutual distances at least three has size at most $k$. Otherwise pair $k+1$ such points with distinct arbitrary partners in $B'$. Operate successively. The remaining first endpoints gain no new neighbours, so their mutual distances stay at least three. All remaining cross distances stay at least four by (1), applied to each remaining cross pair. Indeed the cost in the parallel direction is at least $3+1$ and in the crossed direction at least $4+4$. This gains $k+1$ vertices.

At slack one and with at least two points on each side, (1) gives the sharper
$$
              \max_{a,a'\in A}d(a,a')+\max_{b,b'\in B'}d(b,b')\le3.
$$
Take any two distinct points from each shore, paired across. The crossed alternative costs at least eight. Hence one shore is a clique and the other has all distances at most two. Also after **any single deletion from $G$** the diameter is at most five. On a geodesic of length at least six use pairs of positions $(0,4)$ and $(2,6)$, contradicting (1). Disconnection is impossible too. Every vertex of $G$ has degree at least two, since deleting a vertex and its neighbours drops the cap by one and $M(C)-M(C-1)\ge2$ by disjoint union with an edge. Two components would therefore each have at least two vertices and violate the shore inequality.

## 4. A necessary correction to the conflict test

Take the disjoint union of an edge $xy$ and a path $p,t,q$. Use far pairs $x,p$ and $y,q$. There is just one crossing edge. Gluing $x,p$ gives a new point adjacent to $y,t$, putting $y,q$ at distance three. Trying both operations simultaneously with their original rows gives a triangle-free graph containing the independent set consisting of $p,q$ and both new points. Its size four beats the old rank three. This is a local control for the decoding issue, with no extremality claim.

[Checks](distance_recovery.py) verify the metric update, rank preservation and multiple operations on small controls including marked edges and overlapping neighbourhoods. These proofs leave open the concentrated case. In particular, diameter three at maximum order does not prove $L(C)=M(C)$ or improve the diameter bound for every minimum-marked graph of the smaller prescribed order.
