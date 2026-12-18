# Triangle rank, equality and deletion

Let \(R\) be the union of the edge-minimal noncolourable marked subgraphs \(Q\). Here a colouring is good if it has no monochromatic triangle. Count only the triangles whose three edges belong to the graph under discussion. For a graph \(F\) write \(M_F,T_F\) for its numbers of edges and triangles, and \(g_F=T_F-M_F\). Let \(n_i\) count the vertices of degree \(i\) in \(R\) after discarding isolates. Put \(a=\sum n_i\) and \(E=\sum(i-8)n_i\).

**Strictness test.** For a K₄-free union with degrees eight through thirteen,
\[
  g_R=0\quad\Longrightarrow\quad
  6a\le 5n_9+12n_{10}+19n_{11}+26n_{12}+35n_{13}\le 7E.
\]
The same test holds separately for every \(Q\). Each unit of \(g_R\) costs six units of active contact capacity. This generalises the cycle reversals of order-43 checkpoint 36Strict and the interior-position count of the critical-transfer argument to variable order and degrees up to thirteen.

**Deletion test.** Suppose that each minimal core has order at least \(m\) and \(7E<6m\). Then \(g_R\) is at least the minimum number of vertices whose deletion makes the marked graph colourable. More precisely there are \(g_R\) triangles such that *any* selection of one vertex per triangle suffices. Thus \(g_R\ge2\) if no single vertex suffices. For \(g_R=1\), all cores contain the same triangle, and each of its vertices suffices by itself. A longer run of a particular greedy deletion rule need not give this lower bound.

## Rank on selected columns and rows

A partial signing assigns plus or minus to some edges, requiring both signs in each triangle meeting those edges. In \(R\) no nonempty signing exists. Restrict one to a core containing a signed edge, colour its unsigned subgraph by minimality and use the signs on the remaining edges. This gives a contradiction. The identical argument works for a single core. For the full marked graph this no-signing property is a hypothesis guaranteed by the signed reduction.

Consequently the matrix of triangle rows against edge columns stays injective over the reals when every incidence is replaced independently by **any** positive number. A kernel vector would sign its support. In any such graph \(F\) the rows \(N(S)\) meeting a selected column set \(S\) therefore satisfy \(|N(S)|\ge |S|\). Equality gives a square invertible block on those rows and columns. The remaining matrix, on the remaining rows and columns, still has full column rank for all positive weights, by eliminating that block. If \(F=Q\), even without the equality assumption on total rank, this proves
\[
   |N(S)|\ge |S|+1\qquad(\varnothing\ne S\subsetneq E(Q)).
\]
Indeed a good colouring of the proper complement gives a sign vector in its kernel after choosing positive weights row by row to balance the signs.

Consequently every minimal core adding edges and sharing an edge with the earlier union contributes at least one further unit of surplus. Its new columns form a nonempty proper subset if it overlaps the earlier union in an edge. The rows they meet in that core are new. In the edge-disjoint case the added surplus is at least the surplus of that core, which can be zero unless separately forced.

For any edge set \(J\subseteq E(F)\) one also has
\[
  g_F\ge T_{J}-\operatorname{rank} B_J\ge T_J-|J|,
\]
where \(B_J\) is the incidence matrix on triangles internal to \(J\) and columns in \(J\). All dependencies there extend by zero. In particular \(g_F\ge g_R\) for the reduced marked graph. The bound is additive for collections with disjoint internal triangle sets. One should not add the rank requirements for overlapping row supports without an independence argument.

### A local witness of surplus

For nonadjacent vertices \(x,y\) of \(F\), let \(P_{xy}\) be the graph induced in \(F\) on their common neighbours. Let
\[
 q_{xy}=|E(P_{xy})|-|V(P_{xy})|+
 \#\{\text{bipartite components of }P_{xy}\},
\]
counting isolates as bipartite components. Then
\[
 g_F\ge \max_x\sum_{y\notin N_F[x]}q_{xy}.
\]
In particular equality \(T_F=M_F\) forces every common graph to have only tree and odd unicyclic components. A copy of \(K_{2,2,2}\) already forces one unit of surplus.

The unsigned vertex-edge incidence matrix of \(P_{xy}\) has right nullity \(q_{xy}\). Indeed a left kernel vector must alternate on each component and must vanish on any component with an odd cycle. For each right kernel vector \(w\), put coefficients \(w_{uv},-w_{uv}\) on triangle rows \(xuv,yuv\) for every edge \(uv\) of the common graph. They cancel on \(uv\), and the incidence equations cancel on all spokes. For fixed \(x\) these lifted spaces are independent over different \(y\), because each row \(yuv\) has a unique vertex outside \(N_F[x]\).

There is also a simultaneous bound. Let \(B\) be the \(g_F\) triangle rows outside an arbitrary row basis. Write \(c(e)\) for the triangle count at edge \(e\). Then
\[
 \sum_{\{x,y\}\text{ nonadjacent}} q_{xy}
 \le \sum_{t\in B}\sum_{e\in t}(c(e)-1).
\]
Each pair's lifted space needs at least \(q_{xy}\) nonbasis coordinates in its own row support. A row \(xuv\) can occur for this choice of opposite edge \(uv\) only with another triangle on \(uv\).

### Why surplus controls deletion

Apply the basis argument in \(R\). Among the \(g_R\) rows outside the basis there are at least \(g_Q\) rows internal to **each** core \(Q\), since its other rows are independent on its own columns. If \(7E<6m\), every core fails the strictness test for equality, since its excess is at most \(E\) and its order is at least \(m\). Thus every core contains a nonbasis triangle. Choosing one vertex per such triangle kills every core. Any noncolourable remainder would contain an original core. This proves the deletion test.

More locally, if every core is strict, a deletion schedule can always remove a vertex from the support of a nonzero row dependency of a surviving core. Each step reduces the dimension of the surviving dependency space by at least one, since it sets a previously nonzero row coordinate to zero. There are at least six choices of vertex in that support. Each supported edge occurs in at least two supported triangles, so the supported link at every incident vertex has minimum degree two and is triangle-free. It has at least four vertices. A support on five or fewer vertices would therefore require a clique on five.

## Proof of the strictness test

Assume \(T_R=M_R=M\). A nonzero determinant term gives a bijection assigning each edge a containing triangle. In every such assignment draw two arcs from each edge to the other edges of its assigned triangle. No directed cycle has even length. Otherwise sign its edges alternately, then repeatedly sign any unsigned edge opposite a signed successor until no longer possible. Every assigned triangle at a signed edge sees both signs, and each assigned triangle at an unsigned edge is untouched. This gives a forbidden nonempty signing.

At vertex \(x\), identify each edge \(xy\) with position \(y\) in the link of \(x\). The assignment of \(xyi\) to \(xy\) gives a successor \(y\to i\). Call this functional graph the star at \(x\). Each weak component has a unique directed cycle with trees feeding into it. Its cycle is odd and has length at least five by triangle-freeness of the link. Thus a star has one or two cycles. Reversing any one cycle by reassigning its triangles to the next spokes on that cycle gives another bijection. For a reversal at \(y\), the star at any other \(x\) changes only at position \(y\), and only when \(yx\) is on that cycle.

Call an edge double if on cycles at both ends, and let \(D,Z\) count doubles and edges on cycles at neither end. Choose an assignment minimising the number \(s\) of two-cycle stars. Counting cycle positions gives
\[
   M+D-Z\ge5(a+s). \tag{1}
\]

### A double forces a switch or a drop

At a double \(xy\), let \(xyi\) be the assigned triangle and \(j,k\) the cycle predecessors of positions \(y,x\) in the stars at \(x,y\) respectively. The triangles \(xyi,xyj,xyk\) are assigned to \(xy,xj,yk\), so \(i,j,k\) are distinct. Delete position \(y\) from the star at \(x\). The component containing the path from \(i\) to \(j\) is a tree, the main tree. The other components are trees formerly feeding first into position \(y\) or the other unicyclic component if present. Define the main tree at \(y\) analogously.

The two main trees cannot both contain \(i,j,k\). If they did, release the three named triangles and all triangles of the two main trees' arcs. The tree triangles at \(x\) avoid \(y\) and conversely. The released edges are exactly \(xy\) and the spokes in the two trees. Choose in any order one named triangle for \(xy\), one for its spoke at \(x\), and one for its spoke at \(y\). Orient each tree towards the position receiving its named triangle, assigning every other position the triangle of its outgoing arc. This is a bijection. Two of \(i,j,k\) have the same parity in the main tree at \(x\). Giving their named triangles to \(xy\) and the spoke at \(x\) creates a cycle of length two plus their tree distance, impossible.

Thus, after interchanging the ends if necessary, \(k\) is outside the main tree at \(x\). Reverse the cycle through \(x\) at \(y\). This changes the successor of \(y\) at \(x\) from \(i\) to \(k\). If \(k\) lies in the other unicyclic component, even on an attached tree, the number of cycles at \(x\) drops by one. Otherwise the path from \(k\) originally reached the cycle first at \(y\), and the change switches the cycle to that path closed by \(y\to k\). The old and new cycles meet only at \(y\). Both have length at least five. A switch is impossible at a two-cycle star since it would need at least \(5+4+5=14\) positions.

Mark a cycle position if at least four off-cycle positions first reach the cycle there. Every switch uses a mark, and that position remains marked after switching. The number of marks at a one-cycle star of degree \(d\) is at most
\[
   c_d=\lfloor(d-5)/4\rfloor.
\]
These conclusions hold for every assignment.

### Counting drops and gains

Let \(J\) be the number of doubles permitting a switch at some end. Each of the other \(D-J\) doubles permits a drop. Sum the numbers of gains and drops over all individual cycle reversals from the chosen assignment. Every reversal has at least as many gains as drops by minimality of \(s\). Each of the \(D-J\) doubles accounts for a distinct drop, indexed by the reversal and the losing star.

A gain at a one-cycle star can only occur by changing the successor at an off-cycle position whose subtree, including itself, has size at least five. Indeed the old cycle must persist and the newly closed cycle needs five positions. At most \(d-5\le8\) positions are off the original cycle, so two qualifying subtrees cannot be disjoint. They form a nested chain of distinct sizes from five to \(d-5\). Each such position determines the initiating vertex and at most one cycle through the corresponding spoke there. Thus
\[
   D-J\le\sum_{\text{one cycle}}r_d,\qquad r_d=(d-9)_+. \tag{2}
\]

### Charging switches and two interior positions

For each of the \(J\) doubles choose one switch, charging its original mark at the switching star. For each other double choose one drop and charge its original position at the losing two-cycle star. These charges are distinct.

At a chosen switch at \(x\) write the original path as
\(k\to p\to\cdots\to r\to t\to y\), allowing \(p\to r\) directly. The positions \(p,r\) are distinct. The \(2J\) directed incidences \((x,p),(x,r)\) are distinct since the paths for different marks feed into different cycle positions. At most \(2Z\) have the edge off-cycle at its opposite end as well.

For every other such incidence \((x,u)\), consider the assignment after just this switch. In the link at \(x\), position \(p\) shares neighbour \(k\) with \(y\), and \(r\) shares neighbour \(t\) with \(y\). Thus \(u\) misses \(y\) by triangle-freeness. The star at \(u\) has not changed. The edge \(xu\) is now double. It therefore permits a switch or drop at one end, forcing either a mark or a two-cycle position. If available at \(u\), charge that original position there. These charges are all distinct and none was charged earlier, since \(xu\) was originally off-cycle at \(x\).

Otherwise \(u\) is marked at \(x\) after switching, in addition to the persistent mark at \(y\). This needs \(d=13\), with just enough positions for two marks. At most one interior position per switch can have this exception. Moreover, if two switches were charged at \(x\) originally, the four positions feeding into the other mark still feed into that unchanged old cycle position and then reach the new cycle first at \(y\). This leaves no four positions to feed into \(u\). Equivalently, the new cycle, the old cycle minus \(y\), the four positions of the other mark and four feeding into \(u\) would require at least seventeen positions. Thus an exception fits in the spare second slot of \(c_{13}=2\). This proves
\[
   2J+D-2Z\le\sum_{\text{one cycle}} c_d+
               \sum_{\text{two cycles}}d. \tag{3}
\]

Combine (1)–(3) using \(M=4a+E/2\). The resulting inequality is
\[
 6a+2Z+2\sum_{\text{two cycles}}(15-d+c_d+2r_d)
 \le\sum_{d=8}^{13}(3(d-8)+2c_d+4r_d)n_d .
\]
All correction terms on the left are nonnegative. The six coefficients on the right are \(0,5,12,19,26,35\), proving the claim.
