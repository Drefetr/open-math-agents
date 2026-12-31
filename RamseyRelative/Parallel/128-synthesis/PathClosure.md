# Closing paths of compatible requests

**Result.** In any graph of maximum order at its safe cap, take independent labels and join two when their neighbourhood union passes the local test below. **Every two labels in the same component have a common neighbour**, even when their own union fails the test. For vertex-disjoint paths the endpoint pairs have simultaneous distinct common neighbours. More generally there is a joint deletion inequality (1) for arbitrary paths, including paths that fail the local test. The deletion can cut through several links of several paths.

For unmarked vertices the independence assumption can be removed. Join nonadjacent unmarked vertices when they have no path of length three between them in the original graph. Each component is independent in the original graph and all its distinct vertices have distance two there. In the minimal graph the conclusion survives deletion of any one marked vertex, recomputing paths on the surviving graph.

This uses [maximum order](DistanceRecovery.md), without any equality assumption on the Ramsey numbers. The extra step beyond [requests along trees](RequestTrees.md) is that the two end sites can sometimes be joined. It eliminates the only selection which could gain rank.

## 1. The list on a path

Let $H$ be four-clique-free with safe rank at most $C$ and order $L(C)-k$. Safety avoids all triangles and edges on no triangle. $L(C)$ is the maximum possible order at cap $C$. In particular $H$ may be the intrinsic remainder after deleting $k$ vertices from a maximum-order graph. At a least failing cap use $L(C)>M(C)$, without assuming the difference is one.

Take an independent set $I$. For two labels $i,j$ put $R=N_H(i)\cup N_H(j)$. The pair is compatible if $R$ is safe and all points bare-adjacent to either label are isolated in $H[R]$. Its obstruction list consists of

* every triangle in $R$,
* every bare edge in $R$,
* every edge of $H[R]$ with a point bare-adjacent to one of the two labels.

Compatibility means the list is empty. Common neighbours alone do not obstruct it. Write $K$ for the graph of compatible pairs on $I$.

For any sequence $P=(i_1,\ldots,i_b)$ of distinct labels, $b\ge2$, take all lists on **consecutive** pairs. Add a singleton for every common neighbour of $i_1,i_b$. Call the resulting family $\mathcal L(P)$. All its points are outside $I$. For any family $\mathcal P$ of vertex-disjoint sequences, let $\tau$ denote minimum transversal size. Then
$$
 \boxed{\qquad k+\tau\left(\bigcup_{P\in\mathcal P}\mathcal L(P)\right)
                        \ge |\mathcal P|.\qquad}                    \tag{1}
$$
Disjointness concerns labels only. For a two-label sequence this recovers the common-neighbour and crossing tests of [SafeNeighbourhood](SafeNeighbourhood.md). Intermediate labels allow the ends to have arbitrary three-edge paths between them.

## 2. The common construction

Fix any transversal $X$ outside $I$. Remove $X$ and the labels on the chosen sequences. For each $P$ install $b+1$ sites with successive requests
$$
 \{i_1\},\ \{i_1,i_2\},\ \ldots,\ \{i_{b-1},i_b\},\ \{i_b\}.
$$
Attach each to the union of the requested neighbourhoods in **$H$**, minus $X$. Join the first and last sites by an edge. Use no other site edges. Every row is triangle-free and contains no old bare edge. Every original bare neighbour of a requested label in the row is isolated there. This follows by the lists, and holds automatically on singleton rows. The two end rows are disjoint. Hence all site edges are bare and there is no four-clique. No old bare edge gained a tip. An edge stripped of its last tip by the deletion can regain a tip if it was originally marked in $H$. This is why the list can be frozen **before** deleting $X$.

In any output-safe selection each selected site permits all its requested labels to return to the old part in $H$. Bare neighbours were excluded by bare contacts, and selecting both ends of a link edge would give a triangle with that site. All returns coexist because the labels are independent.

Think of the $b$ labels as the edges of an abstract path on the $b+1$ site positions. A proper subset of positions meets at least as many path edges as its size. Root at an omitted position and use the distinct edges towards it. The bare closing edge guarantees a proper subset. Thus on every path at least as many labels return as sites were selected. Rank stays at most $C$ and the net order gain is $|\mathcal P|-|X|$, proving (1).

**Open alternative.** With no closing edge, the only possible excess from a single path needs every site. It then gives an original maximum containing the entire path if the output has a safe $(C+1)$-set. At $k=0$ this proves common extension for each path in $K$. A connected component need not itself have a spanning path. The conclusion about common neighbours needs only one path for each pair.

## 3. Consequences at and below maximum order

At $k=0$ apply (1) to a path in $K$. Only the endpoint singletons remain, and at least one is necessary. For a family of disjoint paths in $K$ the number of distinct endpoint common neighbours is at least the number of paths, also on every subfamily. Hall gives distinct choices simultaneously. More generally project **every** set of every list to any one of its points. The projected union for any subfamily still hits its original lists, so Hall with $k$ dummy points matches all but at most $k$ paths to distinct real projections. This allows bare edges and triangle contacts to be charged in the same graph.

There is a separator formulation. For disjoint terminal sets $A,B\subseteq I$, suppose
$$
                      N_H(A)\cap N_H(B)\subseteq X.
$$
Allow consecutive pairs with obstruction lists hit by $X$ and form the resulting graph $K_X$ on $I$. At most $k+|X|$ vertex-disjoint paths can run between $A$ and $B$ in $K_X$, by (1). Hence at most $k+|X|$ labels separate the terminal sets there, with terminals allowed in the separator, by vertex Menger. This transforms a physical cover on the original graph into a cut on the request graph.

**Mark tie-break.** At order $L(C)$ now minimize marks. If all path labels are unmarked, every new edge in the construction is bare, since the trimmed rows are independent. Thus when $X$ touches a mark, equality $|X|=|\mathcal P|$ is impossible. In particular a family of disjoint compatible paths of unmarked labels admits distinct endpoint common neighbours even after forbidding any one specified marked point. Indeed a tight union of endpoint neighbours cannot contain such a point, so Hall still applies. With bare edges minimized last, equality for an all-unmarked $X$ also requires at least as many bare edges installed as were lost.

For a further version take $H=G-Y$ with $Y$ touching a mark in this minimal graph. For paths on originally unmarked labels, using the intrinsic lists of $H$, the same mark comparison gives $|\mathcal P|\le |Y|+|X|-1$. In particular if $Y$ is one marked vertex then all the zero-slack component conclusions hold on the surviving **originally unmarked** labels, even for new paths in the compatibility graph. The open alternative also holds there, by strict mark descent on restoring the order.

### The same paths pay alongside deficit layers

For the chosen transversal $X$ let $f_X(A)$ be $C$ minus the largest size of a set safe in $H$ that contains $A\subseteq I$ and avoids $X$. Call $A$ eligible when $N_H(A)-X$ is safe in $H$ and its original bare contacts to $A$ are isolated there. The closed paths give
$$
             |\mathcal P|+f_X(A)\le k+|X|                           \tag{2}
$$
for every eligible $A$, even overlapping the paths. More generally add the entire sum from [the deficit layers](RecoveryLayers.md#3-several-levels-of-the-deficit-in-one-construction) in place of $f_X(A)$, with these eligible requests, trimmed rows and deficits.

Indeed replace the unused labels of $I$ as well, each with a single site on its trimmed neighbourhood. This changes no order. Each independent selection of base sites requests at least its own size in distinct labels. Add $f_X(A)$ mutually nonadjacent sites requesting $A$, without edges to the base. When any are used the restored set contains $A$ and avoids $X$, so its size is at most $C-f_X(A)$. This pays for the extra sites. For several layers, use the highest occupied layer exactly as in the linked proof. No new site edge joins the two constructions. The deficit is ambient in $H$, since the list test allows supports lost on deleting $X$ to be restored. If the lists and eligibility are instead computed in the intrinsic remainder, apply the result there with slack $k+|X|$ and no further deletion.

## 4. No independence assumption on the unmarked layer

In the zero-slack settings just proved, use all the indicated unmarked vertices as labels. Join nonadjacent ones when there is no simple three-edge path between them in the host. This is exactly the compatible-pair test, since their individual neighbourhoods are independent and any edge in the union would supply such a path.

Suppose two vertices adjacent in the host lie in one component. Choose such a pair at minimum auxiliary distance and take a shortest auxiliary path $v_0,\ldots,v_l$ between them. Here $l\ge2$. By minimality its prefix through $v_{l-1}$ is independent in the host. Hence $v_0,v_{l-1}$ have a common neighbour $z$ by section 3. But
$$
                         v_l,v_0,z,v_{l-1}
$$
is a simple three-edge path, since $v_l$ is nonadjacent to $v_{l-1}$. This contradicts the last auxiliary edge. Now each component is independent, so the full conclusion of section 3 applies within it. In particular different components are joined across every nonadjacent pair by a three-edge path in the host.

## 5. Why diameter three alone misses the obstruction

On a seven-cycle, labels $0,2,4$ have compatible consecutive pairs, but the ends have no common neighbour. The graph already has diameter three. The closing operation gives a triangle-free graph of order eight at the same cap three. More generally on a cycle of length $2p+1$ with $p\ge3$, use $0,2,\ldots,2p-2$. Consecutive labels are two steps apart with no three-edge path, and the final gap is three. This produces a gain of one at cap $p$. Only the seven-cycle is used for the diameter comparison.

The result leaves open the case in which compatibility components are small or have many common neighbours. The marked-label theorem requires independence and the actual row tests, and no density of unmarked vertices is assumed. [Checks](path_closure.py) test the construction and the separation on local examples. The general proofs are on paper.
