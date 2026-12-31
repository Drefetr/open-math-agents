# Forced companions and a forest in one maximum

**Result.** Use the [maximum-order choice](DistanceRecovery.md) at the least failing cap. Write $i\Rightarrow j$ for distinct vertices when every original maximum through $i$ contains $j$. Let $I$ be any nonempty independent set of vertices forcing $j$. Then
$$
 \boxed{\quad |I|+1\le |N(I)\cap N(j)|+\tau_j(I).\quad}              \tag{1}
$$
Here $\tau_j$ pays only for incompatibilities **outside** the common neighbourhood, as defined below. Every common neighbour in (1) is marked at $j$. When $\tau_j=0$, one original maximum missing $j$ contains a forest on these common points with one edge labelled by each request. Forest edges encode choices of blockers, not necessarily adjacencies of the original graph. Every choice of projections of the actual blockers admits such a forest.

In particular if a single vertex $i$ forces $j$, they have at least two common neighbours, both ends are marked, and the marked degree strictly decreases from $i$ to $j$. Section 2 gives a quantitative test for simultaneous inclusion and avoidance with arbitrary independent sets on both sides.

## 1. The order and the direction

Write $s$ for safe rank, avoiding bare edges and triangles in a four-clique-free graph. Take $G$ of maximum order $L(C)$ at rank at most $C$, then minimize marks, then bare edges. In a first failure $L(C)>M(C)=R(3,C+1)-1$. Write $g(v)$ for marked degree. We only need the excess over $M(C)$ to guarantee some mark.

For any safe row $R$, attach a new point just to $R$. No old bare edge becomes marked and no four-clique occurs. By maximum order there is a safe $(C+1)$-set using the point, giving an original maximum $T$ which misses all isolates of $G[R]$ and takes an independent subset of $R$. For $R=N(i)$ this forces $i\in T$, by maximality. Hence implications are never vacuous. This extends [the request argument](CommonRequests.md) to the unknown extremal order.

Erase any edge $ix$. If marked, the number of marks decreases. If bare, the last tie-break applies. Either way there is a safe $(C+1)$-set $W$ after erasure. The only original conflicts it contains use both $i,x$, so both occur and deleting either gives an original maximum. Consequently $i\Rightarrow j$ implies $ij$ is absent. Also $W-x$ contains $j$, so $W-i$ contains $x,j$. Thus $jx$ cannot be bare. This works **simultaneously** for all companions of $i$. Together with $x$ they lie in one maximum, for each $x\in N(i)$.

Suppose $j$ is marked. In $H=G-j$ no intrinsic $C$-set contains $i$. Write $\ell$ for the number of marks lost. If the intrinsic marked degree of $i$ in $H$ were at most $\ell$, add a point to $H$ on row $N_H(i)$ omitting one marked neighbour if available. The new marks cost strictly less than $\ell>0$. An excess would yield an intrinsic $C$-set of $H$ compatible with this row. If missing $i$, discard the omitted neighbour if present and insert $i$. This works because every other original bare neighbour in $H$ was excluded, and every link edge avoiding the omission was forbidden by the new point. The resulting set through $i$ contradicts the implication. This is the [one-point exchange](MarkedRequests.md), giving $g(i)>\ell\ge g(j)$. Section 3 rules out an unmarked $j$.

## 2. A joint inclusion and avoidance bound

Let $I,Y$ be disjoint independent sets, with no restriction on edges between them. Write $U=N(I)-Y$ and $D=U\cap N(Y)$. Neighbourhoods of sets denote unions of open neighbourhoods. Choose $X\subseteq U-D$ so that $J=U-(D\cup X)$ satisfies

* $J$ is safe in $G$,
* every point of $J$ bare-adjacent to a label in $I$ is isolated in $G[J]$.

The minimum $|X|$ is $\tau_Y(I)$, with $\tau_j$ denoting $Y=\{j\}$. Equivalently hit each bare edge, triangle and edge incident to a bare neighbour of a label, within $U-D$. The last type refers to bareness of the contact to the label.

Apply section 1 to the row $Y\cup J$. There are no edges between its parts. Fix the resulting maximum $T$ avoiding $Y$ once for all that follows. For each $i\in I-T$ take the actual blockers in $T$ at $i$, namely its bare neighbour singletons and its link edges with both ends selected. Each meets $D\cup X$ by the row conditions. Project **each** to any one of its points in $D\cup X$. Write $P_i$ for the resulting set of points and $P(B)$ for their union over $i\in B$.

For every $B\subseteq I-T$ we have
$$
 \delta_Y(B):=C-\max\{|S|:S\text{ safe},\ B\subseteq S,\ S\cap Y=\varnothing\}
                  \le |P(B)|-|B|.                                    \tag{2}
$$
Indeed $(T-P(B))\cup B$ works. Independence prevents new conflicts using two labels. This holds in the **original** graph with every original tip. Taking $B=I-T$ even retains $I\cap T$, so
$$
                \delta_Y(I)\le |P(I-T)|-|I-T|.
$$
For example when $|D|+\tau_Y(I)\le1$ some maximum contains the entire $I$ and avoids $Y$. If any label is missing from the constructed maximum, the one payment is covered by one insertion. This criterion works for marked labels and arbitrary overlaps.

## 3. Strict Hall and the forest

Suppose every label individually requires at least one point of $Y$ in every maximum containing that label. Then $I\cap T=\varnothing$, and (2) gives
$$
              |P(B)|\ge |B|+1\qquad(\varnothing\ne B\subseteq I).    \tag{3}
$$
In particular there is a matching even after forbidding any one projected point. This proves (1) for a singleton $Y$, since all points counted are selected in $T$. By section 1 the common points are marked at $j$. For one label $U-D$ lies in a single neighbourhood with its bare contacts isolated, so $X$ can be empty. Thus $g(j)\ge2$, completing the direction argument. Implication is transitive on distinct points and strictly descends in marked degree. For a single label the same $T$ actually contains two disjoint blockers. Otherwise the blocking family has a common point, since its pairs form a triangle-free graph. Removing that point would allow the exchange.

For clarity, (3) is equivalent to choosing two distinct points from each $P_i$ so the resulting labelled edges form a forest. Necessity follows by counting vertices of any nonempty subforest. For sufficiency induct on the number of labels. A single label is immediate. If a nonempty proper subfamily $B$ is tight, build its tree by induction on $P(B)$, then contract $P(B)$ to one point in the other lists. Any remaining subfamily $A$ touching the contracted point has at least $|A|$ points outside it by (3) on $A\cup B$, so (3) persists. Untouched subfamilies keep their lists. Expand the contracted point in the resulting forest, using an allowed original endpoint for each incident edge. If no such tight subfamily exists, choose two points of any one list, contract the chosen pair, and drop that label. Every nonempty remaining union could afford the loss of one point. Expand after induction and insert the chosen edge.

For $Y=\{j\}$ this forest uses only common neighbours and the selected exceptions in $X$. It can be rooted to match labels to children while avoiding a prescribed point. The forest can change with the projection. The maximum $T$ does not. Different rows may give different maxima.

## 4. Why the single extra point matters

Take a path on an even number $p+1\ge4$ of points $0,\ldots,p$ as an indexing device. Give each path edge its own independent label adjacent to its two ends. Do not install the path edges. Instead match each point in the first half to the point half a period later. Add $j$ adjacent to all points. No matching edge joins consecutive indices. The graph is four-clique-free, all label contacts are bare and all common points are marked at $j$.

The set of all points is safe of size $p+1$. With $j$ absent and any nonempty family of labels present, at least one more point than labels is excluded by the path forest. With $j$ present, the same bound gives size at most $p+1$ if any labels are present. With no labels the triangle at $j,0,(p+1)/2$ rules out the full set plus $j$. All labels with $j$ attain the cap. Thus every label forces $j$, and the row consisting just of $j$ admits the all-points maximum. Projection gives exactly the original path with equality in (3) on the full family.

This control illustrates the local exchange only. Its order is below Ramsey failure order and its bare edges need not be essential.

[Checks](companion_forest.py) test the path construction, simultaneous projections and forest extraction. This is a paper result. It gives no universal reason for a large forced family or for small cleaning cost.
