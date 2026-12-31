# Moving the selected region by matching exchanges

**Main theorem.** In a minimum-marked first failure fix **any** original erasure witness $W$ of size $C+1$ for $uv$. In even order every edge from $W$ to its exterior extends to a perfect matching pairing all of $W$ outwards. In odd order fix $u$ as the singleton. Every edge from $W-u$ to the exterior extends to such a pairing of $W-u$. Either endpoint may play $u$.

Consequently every exterior vertex can enter the selected region by a single alternating cycle from a given admissible pairing if it is not already there. The representatives $W$ stay fixed and independent in the new comparison graph. This is an existence statement for each requested arrival separately. The matching may have to give up bare edges. The theorem does not produce a safe transversal.

## 1. Bare rotations and their limit

Write $B$ for the original bare edges, $M$ for a perfect or near-perfect matching and $H_M=(V,B\cup M)$ for the [adjacent-class comparison](AdjacentClasses.md). For an $H_M$-independent selection $I$ write $m(i)$ for a mate when present. Put an arc $i\to j$ for distinct members of $I$ if $m(i)j\in B$. Such an arc means switching $i$ to its mate would require vacating $j$. A singleton has no outgoing arcs.

For a directed simple cycle replace $i\,m(i)$ by $m(i)j$ along its arcs. All classes on the cycle are distinct. The new matching keeps $I$ independent and the gain in bare edges is exactly the number of marked matching edges on the cycle. Hence at a bare maximum every nontrivial strongly connected component consists entirely of bare pairs, since each vertex in it lies on a cycle. This holds even when optimizing subject to keeping $I$ independent. With a prescribed pair delete its node before taking components. A larger component containing that node need not have the same property.

For a region $U$ of $2k$ vertices perfectly paired by bare edges, every safe $k$-set in $U$ meets every such perfect pairing once per pair. The converse is understood with the safety test still imposed. Thus internal bare rotations cannot change existence of a safe full transversal. We now allow the set of mates to change.

## 2. Order input for the exchange proof

Write $n=M(C)+1$ with $M(c)=R(3,c+1)-1$. The argument distinguishes the order function $M(c)$ from the matching $M$. Use the [inherited comparison and ordinary merge](../111-synthesis/Bridge.md) and the [adjacent pairing proof](AdjacentClasses.md#1-choosing-the-pairs). In particular $C\ge13$, $\Delta_1=M(C)-M(C-1)\ge4$, and merging positive ranks with larger one at least three gains at least two beyond disjoint union. All ranks of vertex sets here use forbidden sets frozen in $G$. A piece of rank $a<C$ has order at most $M(a)$ by induced restriction.

We record the arithmetic for later use. For $q\ge2$ positive ranks of sum at most $c$, where $c=C$ or $C-1$,
$$
 \sum_i M(a_i)\le M(c)-q,\qquad
 \sum_i M(a_i)\le M(c)-q-1\quad(q\ge3).                       \tag{1}
$$
If some rank is at least three start with it and gain $2(q-1)$. Otherwise $\sum_i M(a_i)+q\le3c$. The 13-vertex circulant and remainder graphs in the adjacent pairing proof give $M(c)\ge3c+1$ for $c\ge12$.

For any safe set $T$ let $J_T$ be $G$ with all edges inside $T$ suppressed **for matching purposes only**. After deleting $Z$, the ambient ranks of the components of $J_T-Z$ sum to at most $C$. In fact any original forbidden set on surviving vertices is connected in $J_T$. A bare edge cannot be inside $T$, and a triangle has at least one vertex outside $T$ which joins its other two vertices. Taking the union of local maxima proves the claim.

If there are $q\ge2$ components then
$$
                             |Z|\ge q+2.                         \tag{2}
$$
For $q\ge3$ use (1). For $q=2$, a violation requires $|Z|=3$ and equality in the first bound of (1). The small-rank case had an extra unit, and the ordinary merge gains at least the smaller rank plus one. Thus one component has rank one and full order two. Its two vertices form a bare edge, and at least one of them, say $x$, lies outside $T$. Every vertex of $G$ has degree at least $\Delta_1$, since deleting its closed neighbourhood permits its return. So $x$ sees all three vertices of $Z$ and its partner sees none of them by bareness. Any edge from the partner to the other component is internal to $T$ and has a tip outside $T$ by safety. That tip must lie in $Z$, a contradiction. There would therefore be no edge even in $G-Z$ across this separation, contrary to [four-connectivity](CoupledSeparators.md).

In particular deleting any two vertices of $J_T$ in even order, or any three in odd order, leaves a perfect matching. For a further deletion of $s$ vertices, (2) bounds the number of odd components by $s+1$ (also true with at most one component). Parity reduces it to $s$, so apply Tutte.

## 3. Prescribing an outward pair on a full witness

Recall that $W$ is safe in $G-uv$, so every original triangle inside it contains $uv$, and no original bare edge lies in it. Each edge of $G[W]$ except $uv$ has a supporting tip **outside** $W$ in $G-uv$, since it is supported there and $W$ is triangle-free there. Write $J_W=G-E(G[W])$.

**Odd order.** Take $T=W-u$. For any prescribed $xy$ with $x\in T$ and $y\notin W$, delete $u,x,y$ from $J_T$. Section 2 gives a perfect matching. Restore $xy$ and leave $u$ unmatched. This uses no edge inside $W$.

**Even order.** Take any $xy$ with $x\in W$, $y\notin W$. We prove $J_W-\{x,y\}$ has a perfect matching. Otherwise Tutte and parity give a set $Z$ containing $x,y$ for which $J_W-Z$ has $q\ge |Z|$ components (already that many odd ones). Put $z=|Z|$.

The sum of their ambient ranks is at most $C+1$. Every crossing forbidden set would have to be a triangle wholly in $W$, since any outside vertex in a triangle joins its other two vertices. Dropping $u$ from a union of maxima suffices. A sum at most $C$ contradicts (1). Thus the sum is exactly $C+1$. **Every** union of local maxima contains a crossing triangle through $uv$, so both endpoints survive and each belongs to every maximum of its component. Removing either lowers its local rank by one.

* If $q=2$ then $z=2$. If the endpoints are separated, removing both lowers the total rank to $C-1$. By smaller-cap comparison and disjoint union, $n-z-2\le M(C-1)$, contrary to $\Delta_1\ge4$. If they are together there is a tip $t$ of a crossing triangle in the other component. Both $ut$ and $vt$ have supporting tips outside $W$. Each must lie in $Z$ or it connects the components. They are distinct by four-clique exclusion. But only $y$ lies outside $W$ in $Z$.
* Let $q\ge3$. If either endpoint belongs to a component of rank at least two, remove that endpoint. The same pieces now have $q$ positive ranks of sum $C$, even if a piece disconnects. By (1), $n-z-1\le M(C)-q-1$, impossible.
* Otherwise the endpoints are in distinct rank-one components since $\{u,v\}$ is safe. Each is a singleton component by compulsory membership in every local maximum. Each has at least three neighbours outside $W$. Indeed deleting $u,v$ and the exterior neighbours of $u$ permits returning $u$, since every original forbidden set through $u$ inside $W$ uses $v$. Thus its exterior degree is at least $\Delta_1-1$, and similarly for $v$. All those neighbours of $u$ lie in $Z$, as does $x\in W$. Hence $q\ge z\ge4$. Removing both singleton pieces gives $n-z-2\le M(C-1)-(q-2)$ by (1), again impossible.

This proves the even case after restoring $xy$. Neither proof assumes an arbitrary Ramsey selection has the special support property of $W$.

## 4. Changing the actual selected region

Use the singleton convention of the theorem. Every exterior vertex $y$ sees $W-u$, since this is a maximum safe set and otherwise $y$ could be added. For any admissible matching $M$ avoiding edges within $W$ let
$$
                 U_M=W\cup\{m(w):w\in W\text{ matched}\}.
$$
If $y\notin U_M$, prescribe an incident pair $xy$ as above. Take the symmetric difference with the matching supplied in section 3. Switching **only the alternating cycle containing $xy$** keeps every pair out of $G[W]$, brings $y$ into the region and expels at least one previous mate. The singleton stays fixed. Every resulting comparison graph has $W$ as an independent selection of size $C+1$. The initial and final regions may overlap extensively. No particular departing mate is guaranteed.

At a bare maximum among matchings with these restrictions, the exact loss in bare count for forcing $xy$ equals the minimum over such single cycles of
$$
     \#\{\text{old bare edges on the cycle}\}
      -\#\{\text{new bare edges on the cycle}\}.                     \tag{3}
$$
Indeed all other cycles have nonnegative loss, and each cycle can be switched alone. Thus a zero-cost arrival preserves optimality exactly when some such cycle ties. This statement uses a constrained maximum. A global maximum need not even keep $W$ independent.

The distinction is real in general matching theory. Take a four-cycle $0,1,2,3$ and a fifth vertex joined only to 0 and 1. Leave that vertex unmatched. For the selection $\{0\}$ the pairing $03,12$ is all bare, but bringing in 1 forces $01,23$ and loses one bare edge. This illustrates the optimization issue only, with no first-failure or erasure-witness claim.

## 5. A region change that really does decode

Use the [odd cycles attached to a triangle](AdjacentClasses.md#5-why-adjacency-alone-is-insufficient). In each cycle write the vertices in order as the root $y_i$ followed by path positions $1,\ldots,2t_i$. Match the triangle vertex $x_i$ to $y_i$ and the path consecutively. Take $I$ to consist of all three $x_i$ and all odd path positions. Add a separate matched edge $zw$. Without further edges neither added vertex can ever be brought in by a perfect matching on this graph.

Now include $x_1z$ and $y_1w$ in the original graph **before** testing either matching. They complete a bare square with $x_1y_1$ and $zw$. All matching edges are bare. With the old pairing the region is unchanged and has no safe full transversal, since every cycle forces its $x_i$. Rotate the square, keeping $I$ fixed. The new region gains $z$ and loses $y_1$. Replacing $x_1$ by $z$ in $I$ gives a safe full transversal. The exchange preserves the maximum bare count. This illustrates a real gain for the decoder, without asserting first-failure order.

## 6. Boundary of the result

For every erasure witness the union of attainable regions is now the whole graph. In particular the obstruction cannot be justified by saying exterior vertices are unreachable. The remaining problem is simultaneous. Different arrivals may need incompatible cycles, and the new representatives must avoid all original bare edges and triangles in one selection. Neither full coverage by regions nor a cheap cycle proves this. I do not establish the universal comparison.

[Local checks](region_exchanges.py) cover rotation, arrival costs, the supported-edge distinction and failure of unrestricted reachability without the hypotheses. These are paper proofs.
