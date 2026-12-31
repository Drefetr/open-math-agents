# Sharing intermediate labels on a tree

**Result.** At maximum order, take independent labels and a tree on them whose adjacent pairs have compatible neighbourhoods. Mark any $t$ terminals, possibly the entire tree. There must be at least $t-1$ distinct physical points, each shared by two labels. More precisely one can prescribe a closing edge for each terminal path subject to a bipartite rule. The resulting contacts support a spanning tree on the terminals with a different point for every edge.

**Stronger conclusion for the whole component.** There is a spanning tree on all the labels in which every edge has a distinct common neighbour of its **own two endpoints**. Equivalently $H$ contains a tree with every edge subdivided once, with the labels as its original vertices. This need not be an induced subgraph, and the spanning tree need not be the input tree.

The construction recovers $t-1$ vertices when all those contacts are absent. It works when every route between different branches uses the same label. Section 5 separates the gain from disjoint paths by an unbounded amount, even allowing a common preliminary deletion for the paths.

## 1. The terminal test

Use a four-clique-free graph $H$ at safe cap $C$ of order $L(C)-k$, where $L(C)$ is the [maximum order](DistanceRecovery.md). Safety excludes triangles and bare edges. Take a forest $F$ on independent labels $I$, with terminals $D$ meeting every component. Write $J_i=N_H(i)$ and $J_{ij}=J_i\cup J_j$.

Replace the labels by one site for each tree edge $ij$ requesting $i,j$, and one site for each terminal requesting just itself. A closing edge joins either two terminal sites or a terminal site to an edge site. Use the following rules.

* For every two terminals $u,v$ in one component, either join their terminal sites directly or choose one of them $w$ and one edge $ij$ on their unique path **not incident to $w$**. In the latter case join the site for $w$ to the site for $ij$. Repetitions use the same edge.
* The resulting graph on sites must be bipartite.

When terminals are independent in $F$ one can use only terminal-to-edge joins, choosing independently for different pairs. In fact **every vertex can serve as a terminal** by the following construction. Root each tree. Give a terminal site the parity of its depth and an edge site the parity of the depth of its parent endpoint.

* For adjacent terminals use the direct join.
* For nonadjacent terminals of equal parity take the last edge at a deeper terminal (break ties arbitrarily) and join its site to the opposite terminal. This edge leads to the parent since the deeper terminal cannot be an ancestor of the other. Thus the two sites have opposite parity.
* For nonadjacent terminals of opposite parity the path has length at least three. Choose any edge internal to the path, touching neither end. Join its site to the terminal of opposite parity.

Thus the site graph is bipartite also for the full terminal set. Omitting terminals can reduce the cost of the joins in section 2.

For this bipartite arrangement the condition that each terminal path has such a join is **exact** for every independent set of sites to request at least its own cardinality in distinct labels. Indeed, take the subforest of selected edge sites, retaining isolated labels. No component contains two selected terminals, since their entire path would be selected. An $r$-vertex component with edges supplies $r$ labels for $r-1$ edge sites and at most one terminal. An isolated selected terminal supplies itself. Conversely a path with no join from either of its ends to its edges and no direct join permits selecting the two ends and all its edges. They request one label too few. Exactness concerns this counting test, not every possible rank argument.

## 2. Paying for physical contacts

For each tree edge $ij$ list all triangles and bare edges of $H$ inside $J_{ij}$, and all edges there having an endpoint bare-adjacent to $i$ or $j$. An empty list means the pair is compatible. For a direct join $u,v$ list the singletons of $J_u\cap J_v$. For each chosen join $w,ij$ list the singletons of
$$
                            J_w\cap J_{ij}.
$$
Write $\mathcal L$ for the union of lists, $c(F)$ for the number of components, and $\tau$ for minimum transversal size. Then
$$
                  \boxed{k+\tau(\mathcal L)\ge |D|-c(F).}            \tag{1}
$$

Take a transversal $X$ outside $I$. Remove it and the labels. Join each site to its requested neighbourhood union minus $X$ and install the chosen joins. Joined sites have disjoint rows, so their edges are bare. The site graph is bipartite and rows are triangle-free, excluding four-cliques. Every old bare edge survives as bare if both ends remain. An old marked edge stripped of its last tip may regain one. The test uses statuses frozen in $H$ throughout.

In an output-safe selection the old part can take back all requested labels together. Indeed bare neighbours of requested labels are isolated in the corresponding rows and excluded by bare contacts. Link edges cannot be selected together at a selected site. Independence rules out conflicts using two returned labels. Section 1 now proves cap preservation. The net gain is $|E(F)|+|D|-|I|-|X|=|D|-c(F)-|X|$, giving (1).

The [deficit layers](RecoveryLayers.md) can be added at the same time. For instance for a request $A\subseteq I$ whose trimmed row passes the same safety and isolation tests, let $d$ be $C$ minus the largest size of an $H$-safe set containing $A$ and avoiding $X$. Then
$$
                     |D|-c(F)+d\le k+|X|.
$$
Add $d$ isolated sites on that row. When one occurs the restored set contains $A$ and avoids $X$, so its deficit pays for all of them.

## 3. One spanning tree of distinct witnesses

Use a single tree with $t\ge2$ terminals. Project each nonsingleton obstruction on each tree edge to any one point of that obstruction. For each terminal pair $u,v$ make a list $P_{uv}$ consisting of the projected points and singletons on all tree edges along its path, together with the common points for **that pair's** chosen join ($J_u\cap J_v$ directly or $J_w\cap J_{ij}$ indirectly). The choice of projections is fixed before any subfamily is tested.

For every nonempty subset $B$ of terminals,
$$
                 k+\left|\bigcup_{u,v\in B,\ u\ne v} P_{uv}\right|
                                  \ge |B|-1.                        \tag{2}
$$
For $|B|\ge2$ restrict to the minimal subtree spanning $B$ with terminals just $B$. Every retained edge lies on one of the tested paths, so the union hits all its lists. The same joins still lie on the prescribed paths. Apply (1).

It follows that there is a spanning tree on the terminals with a point of $P_{uv}$ assigned to each used edge $uv$, distinct over the tree, except for at most $k$ edges left unassigned. In particular if $k=0$ and every original tree edge is compatible, each indirect join used supplies an actual common neighbour of the prescribed terminal and one end of the prescribed tree edge. For a direct join the assigned point sees both terminals. The intermediate labels may be reused arbitrarily.

Here are details of the combinatorial implication. Add $k$ common dummy colours to all lists. Give each terminal pair parallel edges, one per available colour. Every partition into $r$ parts has at least $r-1$ colours crossing it by (2) on one representative per part. This suffices for a rainbow spanning tree, as the following exchange proof shows.

Take a largest rainbow forest $R$. Start from all outside edges joining different components of $R$. From an outside edge move to the forest edge of its colour if present. From a forest edge move to any outside edge whose ends are in the same component and whose forest path uses that edge. A shortest path to an unused colour would increase the forest. Indeed write it $e_0,f_1,e_1,\ldots,f_l,e_l$ with the $f$ edges inside. Remove the $f$ edges and add the $e$ edges. Colours remain distinct. The edge $e_0$ joins old components. Each $e_j$ for $j>0$ has an old path containing $f_j$ and none of $f_1,\ldots,f_{j-1}$ by shortestness. A cycle using new internal edges is impossible. For its least such index $j$, only $e_j$ crosses the cut of its old tree at $f_j$ among the cycle edges. A cycle cannot use $e_0$ either.

If $R$ were disconnected, no unused colour could be reached. Delete all reachable forest edges, say $a$ of them. Every edge crossing the resulting partition is reachable, either initially, by the path rule, or as a deleted edge. All their colours belong to those $a$ deleted edges. But the partition has at least $a+2$ parts, a contradiction. Discard the dummy assignments to obtain the claim.

## 4. A spanning tree of actual common neighbours

Let $F$ be one tree of compatible pairs on independent labels. For **every partition** of the labels into $r$ nonempty classes let $X$ consist of the points adjacent to labels of two or more classes. Then
$$
                              |X|+k\ge r-1.                          \tag{3}
$$
The parts can be disconnected in $F$. The following choice avoids paying for any overlap internal to a class.

Root $F$. Make one minimum-depth representative of each class a terminal, breaking ties arbitrarily. Give the class of the root colour zero. In increasing representative depth, give every other class the colour opposite to the class of its representative's parent. That parent class has a strictly shallower representative, so the rule is well-defined. Give each terminal site its class colour. Join every two opposite-colour terminals directly.

For two terminals of the same colour take a deeper one $v$, again breaking ties arbitrarily. Join the other terminal $u$ to the edge site for $v$ and its parent. This edge is on the path and is not incident to $u$, since the parent has opposite class colour. Assign that site the opposite colour to $v$. This is consistent for every use of the same edge site, since its deeper endpoint is fixed. Unused edge sites may take either colour.

Every join goes between rows for **different classes**. In the indirect case the class of $u$ differs from that of $v$ by the choice of representatives and from the parent's by colour. Thus deleting $X$ suffices for all joins. Apply (1) with $r$ terminals, proving (3).

Give each pair of labels the list of its actual common neighbours. The colours crossing any partition are exactly $X$. Apply the rainbow argument of section 3 with $k$ dummies. At $k=0$ this proves the claimed subdivided spanning tree. At general slack, discarding the dummy edges leaves a forest with at most $k+1$ components. In fact the same partition proof needs only that the compatibility graph be connected, since one may start with any spanning tree of it.

### Simultaneous trees after arbitrary preliminary deletions

Fix **any** $Z$ outside the independent labels. Form $K_Z$ on the labels by allowing a pair whenever $Z$ hits every obstruction on its tree-edge list from section 2. This may merge previously separate components. Use the original bare statuses. Let $I_1,\ldots,I_c$ be the components and partition each $I_i$ into $r_i$ nonempty classes. Let $X$ be the union outside $Z$ of points seeing different classes **within some one component**. Then
$$
             k+|Z|+|X|\ge\sum_i(r_i-1).                              \tag{4}
$$
Indeed use one spanning tree per component and the representative construction separately on each tree. No intertree join is needed. The single deletion $Z\cup X$ pays for the whole forest in (1).

Consequently, on the $I_i$ together there are forests of total size at least
$$
                     |I|-c-k-|Z|
$$
using **globally distinct** common neighbours outside $Z$ as subdivision vertices. To see this, give each within-component pair its surviving common neighbours and the same $k+|Z|$ dummy colours. Run the exchange proof of section 3 with no pairs between components. If a largest rainbow forest fails to span even one component, deleting $a$ reachable edges leaves at least $c+1+a$ parts. By (4) at least $1+a$ colours cross within components, impossible. Drop the dummy edges. Independence of the entire label set is used here, including across trees.

Equivalently, let $\rho_Z$ be the maximum number of forest edges so assigned inside the components of $K_Z$. Then the exact shortage is
$$
 |I|-c-\rho_Z=\max_{\text{partitions as above}}\left(\sum_i(r_i-1)-|X|\right).
$$
One direction counts internal edges and distinct crossing colours. For the other use the maximum on the right as the dummy budget in the preceding proof. This gives a direct order test for every $Z$. For example at maximum order deleting one point can enable arbitrarily many new compatible pairs, but the entire resulting family can lack at most one edge across all its spanning trees. Testing each component separately would allow one missing edge per component.

### Consequence on unmarked vertices

At maximum order, [path closure](PathClosure.md) already makes each component of the unmarked compatibility graph independent in the original graph. Use any spanning tree of a component of size $p\ge2$. Take **all** its vertices as terminals using the parity rule. There are at least $p-1$ distinct vertices touching two different labels of this component, with the finer assignment of section 3. For each pair on the resulting rainbow tree the assigned point meets a terminal and a different label on the path between the pair.

If marks are minimized at maximum order, both assignments can avoid any one prescribed marked vertex. Indeed neither a tight union in (2) nor a tight crossing set in (3) can contain a marked vertex. Deleting the union and applying section 2 would restore order and lose a mark, since all new contacts on unmarked labels are bare. Removing that colour from all lists therefore preserves both tests. This does not assert simultaneous avoidance of several marked points.

## 5. A separation with one shared hub

For $r\ge2$ take independent labels $h,a_i,u_i$ for $1\le i\le r$ (one hub $h$). Give arm $i$ three exterior points $c_i,b_i,d_i$. Join both $a_i,u_i$ to all three, and join $h$ to all $c_i$. The only further edges are $b_i d_j$ for $i\ne j$. The graph is triangle-free. Use tree arms $h,a_i,u_i$ with terminal $u_i$. All consecutive unions are independent. For terminals $u_i,u_j$ join the site of $u_i$ to the site of $a_j u_j$ for $i<j$. These rows are disjoint. Thus the construction gives $r-1$ extra vertices at the original cap without deletions.

On the same label set **any** family of vertex-disjoint closed paths from PathClosure, even after a common deletion outside the labels, gains at most one net vertex. At most one path uses $h$. For every other path confined to one arm the deletion must include $c_i$ to separate its ends. For each remaining path take its first step between different arms $i,j$. The deletion must hit both disjoint edges $b_i d_j$ and $b_j d_i$. Any particular $b_i$ or $d_i$ is counted for at most two paths, since arm $i$ has two labels. Thus the deletion costs at least one point per nonhub path in total. This comparison concerns the specified label set and the path construction only. The family is below maximum order by the very gain just proved.

[Checks](tree_contacts.py) test site counting, common deletions and the shared-hub construction. These are symbolic paper proofs. A concentrated graph can still have small compatibility components or enough distinct contacts to satisfy every tested tree.
