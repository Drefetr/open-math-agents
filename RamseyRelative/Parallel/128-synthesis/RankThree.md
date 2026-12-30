# Arbitrary erasures and the Ramsey obstruction

**Conclusion.** Removing the binary restriction gives an exact reformulation of simultaneous edge erasure. At order $M(C)+1$ an entire class of supports is impossible independently of minimum markedness. Whenever the untouched triangles admit an edge two-colouring splitting each of them, every legal restoration misses an excess trace with simultaneous outside witnesses. This includes erasing all marks. The remaining existence question is the original erasure problem, so we pause this line here.

All graphs are spanning subgraphs of one finite simple $K_4$-free $G$ unless indicated otherwise. A safe set in a graph avoids its bare edges and triangles. Write $M(C)=R(3,C+1)-1$. Assume the safe rank of $G$ is at most $C$. We use the order hypothesis only in section 3 and do not assume minimum markedness in the reductions.

## 1. Control separating binary signs from unrestricted signs

For the proposed circulant on $\mathbb Z/45$ take circular distances $4,7,8,9,13,16,19$. The [exact check](rank_three.py) finds 315 edges, 405 triangles, no four-clique and triangle-edge incidence rank 315 modulo five. A full minor survives over the reals. Thus no nonzero binary kernel support has a bipartite pairing graph, by the [real kernel implication](KernelDescent.md#1-what-the-binary-test-detects).

Reduction modulo five is a proper vertex colouring. Colour differences $\pm1$ red and $\pm2$ blue. Each colour graph on the five labels is a pentagon, so every triangle is split. There are 180 red and 135 blue edges. Erase blue and retain red. Every triangle loses an edge and contains a retained bare edge. In particular even the all-marks trace test succeeds on this control at its actual safe cap.

Both properties persist for arbitrary positive independent-class blow-ups. The signs pull back. A real incidence-kernel vector restricts on every transversal copy to a real kernel vector there, hence vanishes on every edge. The same proof works modulo five. This separates bipartite pairing from unrestricted signing without deciding the binary **trace** test. The retained triangle-free graph proves the order of every such control is at most $M(C)$ at any valid cap $C$.

## 2. The exact trace reduction and the singleton exception

Choose a nonempty set $S$ of marks, put $F_0=G-S$, and form a hypergraph on $S$ with edges
$$
 E(T)\cap S\quad\text{for every touched triangle }T .
$$
These have sizes one to three. A legal $I\subseteq S$ contains none of these hyperedges. Thus $F_I=F_0+I$ has precisely the untouched triangles. Restored edges are bare and all other retained edges keep their status in $F_0$. There is strict mark loss. The exact condition for cap preservation is that $I$ hit $S\cap E(G[U])$ for every safe $(C+1)$-set $U$ in $F_0$.

There is a useful normalization. Let $D$ be the set of edges forced absent by singleton hyperedges. Put $H=G-D$. For **all** supports with this same $D$ one may use the same list of candidate traces.

* Take all independent $(C+1)$-sets of all inclusion-maximal triangle-free spanning subgraphs of $H$.
* For a particular support retain only sets safe in $F_0$.

Equivalently the first list consists of the $(C+1)$-sets $U$ for which every edge of $H[U]$ has a common neighbour outside $U$ in $H$. In one direction an omitted edge of a maximal triangle-free graph must close a triangle. Conversely start with all edges of $H$ across $U,V-U$. They already prevent adding any internal edge of $U$. Extend greedily within $H$.

**Proof of sufficiency.** Extend any legal transversal of the filtered list to a maximal legal $J$. Suppose $U$ is safe of size $C+1$ in $F_J$. Each internal edge retained in $F_J$ has an outside supporting tip there. For every missing internal edge $e$ of $H[U]$, maximality of $J$ supplies an original triangle through $e$ with both other edges in $F_J$. At least one of these two edges belongs to $J$, since $e\notin D$. That edge is bare, so the tip lies outside $U$. Thus $U$ belongs to the list and is safe in $F_0$, yet $J$ misses its trace, a contradiction. Necessity follows from the full trace test.

In fact all these witnesses coexist in $F_J$. For each missing edge the other selected edges of its witnessing triangle form a set of one or two members of $J$. All those sets have legal union. A singleton constraint gives no such member and its tip may be internal. This is why the common list is formed in $H$. When $D$ is empty, including for every binary support, one list in $G$ itself suffices.

## 3. Order forces a missed trace

Assume $|G|=M(C)+1$. Suppose the untouched triangles admit an edge colouring by red and blue with no monochromatic triangle. For **every** legal restoration $I$, extend to a maximal legal $J$ as above. Form $L$ from all bare edges of $F_J$ and all red edges of its triangles. This is triangle-free, since a triangle in $L$ would be an untouched all-red triangle. Every independent set of $L$ is safe in $F_J$, since every untouched triangle contains red.

By order, $L$ has an independent $(C+1)$-set $U$. It misses $J$ and hence $I$ in the trace test. Section 2 gives all the outside witnesses for this very $U$ simultaneously. No extremizer is identified with any other graph. One can also first extend $L$ to a maximal triangle-free graph inside $H$ and obtain $U$ there.

Consequently **any successful support must leave an edge-Ramsey graph for triangles among its untouched edges**. In particular the all-marks test is impossible at this order, even without minimum markedness. The same argument excludes every support leaving a five-colourable marked remainder by the pentagon colouring of section 1. A surviving Ramsey subgraph is necessary, and gives no guarantee of a legal transversal.

## 4. Why to stop here

Optimizing over all supports and legal restorations is exactly [simultaneous erasure](SimultaneousOwnership.md#1-one-exterior-for-all-simultaneous-erasures). Given a strict erasure simply take its deleted marks as $S$ and restore nothing. Conversely a legal repair erases $S-I$. More canonically, for any proposed output let $K$ be the union of its surviving triangle edges. Take $S$ to be all original marks outside $K$ and restore just the newly bare edges. The untouched triangles are then exactly the surviving triangles and the restoration is legal. Thus varying the presentation of a fixed output does not escape the order obstruction.

The order argument produces missed traces for the colourable remainders, in the direction required by a first failure. For a proper surviving Ramsey subgraph it supplies no successful support. No existence theorem forcing descent there is proved here. The rank-three reformulation alone does not close that gap. The control and reductions are paper arguments with a finite arithmetic check, not a new certified endpoint.
