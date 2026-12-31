# Returning smaller extremizers by adding exterior edges

**Result.** In a minimum-marked first failure, disjoint smaller extremizers can be removed together. Resolve incompatibilities of their return choices by adding edges on the remaining vertices. A descent follows if a single deletion pays for the individually impossible vertices and the triangles through required edges. The construction works for any number of parts. For a pair of unmarked vertices it gives a disjoint path theorem. In particular **every bare edge with unmarked ends lies on at least $\Delta_1(C)-1$ pentagons sharing only that edge and its ends**.

## 1. Return choices and the order budget

Use $n=M(C)+1$, $\Delta_r(C)=M(C)-M(C-r)$ and [smaller-cap comparison](StructuralGuide.md). Work with the original forbidden pairs and triangles, or with the [fixed relaxation](JointWitnesses.md) of rank $C$. In either case independence in the system has size at most $C$. For any induced region, intrinsic safety implies independence in the restricted system.

Choose disjoint parts $D_i$ with positive returns $k_i$, union $D$, and total return $r=\sum k_i<C$. For each part give a graph $F_i$ on it such that **every independent set of $F_i$ can be avoided by a system-independent $k_i$-set in $D_i$**. The following choices use actual vertices of this graph.

* For a part of order $M(k_i)$ and intrinsic cap $k_i$, take $F_i=G[D_i]$. Given an independent row, add a new vertex joined exactly to the row. All new edges are bare, so the old marks stay fixed. Smaller-cap comparison supplies a safe $(k_i+1)$-set which must use the new vertex. This is the avoidance argument of [the sharp batch boundary](BatchBoundary.md#4-a-sufficient-test-using-the-extremal-order).
* For **any** pair take $k_i=1$ and $F_i$ the complete graph on that pair, whether or not the pair is adjacent in $G$. At most one point must be avoided.

The exterior is $O=V-D$. The budget for additional deletions is $b=\Delta_r(C)-|D|$. We require no common choice of a maximum inside any part as the exterior selection varies.

## 2. Project once and eliminate the return variables

Use a variable $a_v$ at each point of $D$, true when the point must be avoided. On each edge $vw$ of $F_i$ impose $\neg a_v\lor\neg a_w$. Ignore constraints wholly in one part or wholly in $O$. Constraints using more than $k_i$ points of a part can also be ignored. For every remaining constraint select one pair in it from different parts, treating $O$ as a single part.

* For an internal pair $v,w$ in different return parts impose $a_v\lor a_w$.
* For $v\in D$, $x\in O$, add the unit $a_v$ to the list $P_x$ triggered by selecting $x$.

All these choices are fixed before selecting exterior vertices. More conservative projections may lose feasible returns. If the resulting base formula (without lists) is satisfiable, eliminate its variables as follows. Delete the set $B$ of exterior points whose list alone is inconsistent with the base. On $O-B$ require an edge $xy$ whenever the two lists together are inconsistent with the base. Write $E$ for these required pairs, including any already adjacent in $G$.

An exterior set activates consistent lists exactly when it avoids $B$ and contains no required pair. To see this, close its units under implications of the base formula. If the closure contains opposite literals, two source units already witness this, possibly from the same list. Otherwise overwrite any satisfying assignment of the base on the forced variables. A newly falsified clause would have a newly false literal, whose negation implies the other literal, impossible. This proves the assertion for arbitrarily many lists.

With a consistent assignment, choose a return in each part missing its true points. All projected constraints are avoided by construction. Thus if the exterior set is independent in the original constraint system, these returns work simultaneously. This is a sufficient rule for actual returns and an exact elimination for the chosen projection.

## 3. The exterior graph and the deletion theorem

On $O-B$ form $H=G[O-B]\cup E$. Let $\mathcal T$ consist of every triangle in $H$ containing a required pair. Then **every satisfiable base projection** in a first failure satisfies
$$
                      |B|+\tau(\mathcal T)\ \ge\ b+1,             \tag{1}
$$
where $\tau$ is the minimum number of vertices meeting every listed triangle.

Indeed delete a cover $Z$ of $\mathcal T$. In $H-Z$ every required edge is bare. Any four-clique would either have been original or would use a newly added edge in a surviving triangle. Original bare pairs still present stay bare, since any new triangle must use a required edge. Surviving original triangles are unchanged. Thus intrinsic safety in $H-Z$ gives original exterior safety and avoids every active incompatibility. By section 2 the rank of $H-Z$ is at most $C-r$. Smaller-cap comparison gives
$$
                    n-|D|-|B|-|Z|\le M(C-r),
$$
as claimed. An inequality violation would produce a contradiction even if the exterior before adding the required edges had excessive rank.

For a single extremizer from the batch boundary one can choose for each mixed constraint any pair $xv$ with $x$ outside it and $v$ inside. Then $B$ is given by individual lists containing an internal edge, and $E$ by pairs of lists whose union contains such an edge. Inequality (1) charges the **whole** exterior, including all points outside the earlier batch. For arbitrary pairs, the base with no exterior lists is always satisfiable if one has prescribed an independent transversal in the system and projects each internal constraint through an omitted point. For a constraint with a point in $O$ one may instead project to that exterior point. Here the transversal must work on the union of the return parts.

## 4. A disjoint path theorem for every two vertices

Take $D=\{u,v\}$ as a single pair. For each endpoint $w$ let $A_w$ consist of its original bare neighbours in $O$ together with a chosen endpoint of every exterior edge forming a retained triangle with $w$. Triangles using both $u,v$ can be ignored. The two lists of exterior triggers are precisely $A_u,A_v$. Delete $Q=A_u\cap A_v$ and put $A=A_u-Q$, $B'=A_v-Q$. The required pairs form the complete bipartite graph $A\times B'$.

Pay any further deletion $Z$ disjoint from $Q$ making both shores independent in the original graph. In the remaining exterior let $L=A-Z$, $R=B'-Z$ and $P$ be all other surviving points. Every triangle through a required pair now consists of a path $l-p-r$ of original edges with $l\in L,p\in P,r\in R$, closed by the required pair. The minimum vertex cover of these paths is exactly the maximum number $\nu$ of vertex-disjoint such paths. Direct the two layers of edges from $L$ to $P$ to $R$, attach a source and sink and give each vertex capacity one, including endpoints. The integral path and cut equality gives the claim. Consequently
$$
                     |Q|+|Z|+\nu\ge\Delta_1(C)-1.                 \tag{2}
$$
For the converse, take any cover after $Q$. If both shores survive they must both be independent, since a surviving shore edge and any point of the other shore give a forbidden triangle. If one shore disappears, independence of the other is unnecessary. Thus the exact price also allows the two options of deleting a whole shore:
$$
     |Q|+\min\{|A|,|B'|,\ \min_Z (|Z|+\nu)\}.                    \tag{3}
$$

If neither endpoint lies in a triangle, $Q$ is their entire common neighbourhood and both shores are independent from the start. Thus there are at least $\Delta_1(C)-1$ internally vertex-disjoint paths of lengths two or four between them, using the common neighbours for length two and the three layers for length four. Adjacent endpoints give $Q=\varnothing$, proving the pentagon assertion. These are simple cycles, without a claim that all are induced. If an endpoint of such an edge has degree exactly $\Delta_1(C)$, every other neighbour there must be used in the packing.

**Marked endpoints.** The path conclusion has a version without the unmarked assumption. Choose any $Y\subseteq O$ making both $G[N_G(u)\cap(O-Y)]$ and $G[N_G(v)\cap(O-Y)]$ bipartite. In each remaining neighbourhood choose one shore per component, including its isolates. For every retained link edge meeting $Y$, use a deleted endpoint as its trigger. For the other link edges use the chosen shore. Original bare triggers outside $Y$ are isolates. Thus after deleting $Y$ the two trigger sets are independent. Apply the same cover proof, paying $Y$ once and then the surviving common triggers and path packing. If $\pi_Y(u,v)$ denotes the maximum number of internally vertex-disjoint simple paths of length two or four in $G-Y$, this gives
$$
                 \min_Y\bigl(|Y|+\pi_Y(u,v)\bigr)
                              \ge \Delta_1(C)-1,                 \tag{4}
$$
with the minimum over these simultaneous bipartising deletions. Indeed the common triggers give length-two paths, and the length-four paths through the remaining three layers avoid them. For adjacent endpoints this prices triangles and pentagons through the same edge, without assuming that their separate maximum packings coexist.

## 5. Why adding the edges matters

In a cycle of length seven remove two adjacent vertices. The remaining five-vertex path has independence number three, equal to the original cap. The two triggers are the path endpoints. The new required edge closes the path to a pentagon, with independence number two and no triangle. For any number of disjoint copies, removing one pair per copy reduces the cap by the full number of pairs after the additions. With plain induced deletion on those same pairs it drops by zero, and one further deletion per copy is necessary to obtain that drop. These examples lie below first-failure order and distinguish the mechanisms on the prescribed regions only.

The general question is whether one can choose the return parts and projection to violate (1) in an actual first failure. The path packing is a necessary condition, and has not established that choice. [Checks](exterior_edges.py) compare the logical elimination with direct assignments, the path price with actual triangle covers, and the change of rank in the controls. These are paper proofs.
