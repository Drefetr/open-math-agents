# Simultaneous restorations and forced supports

**Result.** At the tight separator of [Tip connectivity](TipConnectivity.md), restore any set $U$ of deleted vertices and omit any $j<|U|$ vertices of the large side. One common construction forces at least $|U|-j$ different restored tips at **each** end of the bare pair. Each counted tip must support a blocking edge through a component resistant to replacing its contacts by bare ones. At least $|U|-2j$ tips do this for both ends. The endpoints of the two blocking edges for such a tip are disjoint. A more general order inequality works without a tight separator.

## 1. The order inequality

Work in one least failing cap $C$ at order $M(C)+1$, with [smaller-cap comparison](StructuralGuide.md). For a vertex $p$ discard $p$ and its original bare neighbours. Take disjoint sets $B,U$ in what remains. Require that $U$ misses $N_G(p)$ and that **every edge of $G[B]$ with tip $p$ is bare in $G[B]$**. Call these edges the targets for $p$. Write
$$
                   h=|B|+|U|-M(C-1).
$$
The following procedure is independent of $p$, so the same run works for all qualifying vertices. No independence or size restriction is put on $U$.

On the crossing edges of $G[B\cup U]$ form a graph $L$. Two contacts are adjacent if they are the two crossing edges of a triangle. Label this adjacency by the third edge $e$, internal to one shore. Preserve all edges inside the shores.

* Start with no components of $L$ fixed. A label is active if its edge has a tip inside its own shore or is the label of an adjacency in a fixed component.
* In each unfixed component ask for an independent set of contacts meeting every adjacency with active label. This is 2-SAT, with a negative clause on every adjacency and a positive clause on every active one. Fix the entire component if this is impossible. Repeat until stable.
* In fixed components keep all contacts. In each remaining component keep just a witnessing independent set. Keep isolated contacts as well.

Let $P_p$ consist of the points $u\in U$ supporting a target $ab$ through a fixed component, so both $ua,ub$ belong to that component. Then
$$
                             |P_p|\ge h.                              \tag{1}
$$
In particular for **any** $p$ one can take $B$ to be its neighbours on marked edges and $U$ its nonneighbours other than itself. Four-clique exclusion makes $G[B]$ triangle-free. In that case $h=\Delta_1(C)-b_p$ where $b_p$ is the original bare degree. This gives a conclusion even when no tight cut is known.

## 2. Proof and scope of the procedure

The fixed components form the least closed collection under the displayed rule. Increasing the collection can only add requirements, so each round is forced in any choice of whole components to keep intact for which all others pass the stated test. A bipartite component never needs fixing, since one shore covers every adjacency. Every fixed component thus contains an odd cycle. Tracing newly active labels backwards through strictly earlier rounds ends at an insoluble test using only labels with actual internal tips. A label shared by two components does not by itself require either to be fixed.

Write $H$ for the single output. Every retained contact outside fixed components is bare. Indeed both contacts of any crossing triangle belong to the same component. Original bare edges remain, and every original triangle survives or contains a bare edge of $H$. To see the latter for a lost crossing triangle, if its label is active a retained contact hits the triangle. Otherwise the internal edge has neither an internal tip nor a fixed crossing triangle, and is itself bare. Hence intrinsic safety in $H$ implies original safety. The graph is four-clique-free by inclusion.

Now physically delete $P_p$ from $H$. Every target becomes bare, since only fixed contacts could provide a crossing support. Every intrinsically safe selection there can take $p$ in the original graph. Thus the order left is at most $M(C-1)$, proving (1). In fact any cover by vertices of the triples $\{u,a,b\}$ justifying $P_p$ costs at least $h$, by the same argument. This counts central endpoints and tips together.

The rule is exact only for the stated component tests. Other contact choices might give additional reductions. The order argument never combines selections from different outputs.

## 3. Restoring a separator simultaneously

Use the equality notation of [Tip connectivity, section 4](TipConnectivity.md). The small side is an original bare pair $x,y$, the large side $R$ has order $M(C-1)$, and the separator $Z$ is anticomplete to the pair. The only bare neighbour of either end is the other. All edges of $R$ with tip $x$ or $y$ are bare in $G[R]$.

Take $U\subseteq Z$, $X\subseteq R$, $B=R-X$ and $j=|X|$. Both ends qualify. Apply (1) simultaneously with $h=|U|-j$, then use inclusion-exclusion. The two target edges for a common tip are disjoint since a bare pair has no common neighbour.

There is also a selection statement. When $h>0$, **every** intrinsically safe $C$-set of the common output contains one target for each end. Otherwise that end could join it. Such sets exist by order. Both targets must have surviving fixed supports outside the selection, possibly different tips. A common tip counted by the intersection bound need not be used by this particular selection.

For fixed $p$ and $U$, take just the triples through fixed components before any omission. Every subfamily indexed by $I\subseteq U$ has vertex cover number at least $|I|$. Indeed the triples for $U-I$ can all be covered by $U-I$ itself. Consequently the graph of target edges indexed by $I$ on $R$ has vertex cover number at least $|I|$. If $W_I$ is its set of endpoints, this gives
$$
             |W_I|\ge |I|+\alpha(G[W_I]).
$$
Hall therefore gives injections of $U$ into the two disjoint endpoint sets along fixed supports. This does not imply disjointness of the full triples. The stronger bound after $X$ is obtained by recomputing the entire procedure on the smaller input.

## 4. A local obstruction with a common deletion price

When $U$ is independent, components of $L$ lie within single rows $u$, each identified with a connected component of $G[N(u)\cap B]$. Thus for either end at least $|U|-j$ rows must have a target in a nonbipartite component. There is a separate source condition. At least $|U|-j$ rows must already contain a component failing the **initial** test. Otherwise discard all initially failing rows. The remaining rows do not interact in $L$, the initial labels still depend only on $G[B]$, and no component is fixed at all. This violates (1) on the remaining rows.

Equivalently, for any $X$ the vertices of $Z$ passing all their individual initial tests in $R-X$ induce a graph of independence number at most $|X|$. The same holds for vertices with no target in a nonbipartite link component for a specified end. In particular an independent set of restored points cannot all rely on one small group of internal tips for their initial failures. These assertions do not require picking a common maximum of two smaller extremizers.

## 5. Repeating the comparison at every vertex

Here is a stronger version of (1) that also tests the endpoints of the supporting triangles. Protect every target edge, taking the union for both ends in section 3. Start with the triangles of the common output $H$, or directly with all triangles of the induced graph on $B\cup U$. Use this rule on the current family.

At a vertex $v$ form the link whose edges $ab$ represent surviving triangles $vab$. In a connected component with at least one edge ask for an independent set $I$ of link vertices satisfying both conditions.

1. Include every vertex $a$ there with $va$ protected.
2. Meet every edge $ab$ there for which another surviving triangle contains $ab$.

If successful, remove all triangles of that component at $v$. Iterate until no test succeeds. These tests again use only unit and binary clauses.

**Why this is a graph comparison.** In the current graph keep $va$ for $a$ in $I$ and erase the other contacts of this component only. No protected edge is erased. Each kept contact in the component becomes bare by independence. Each removed triangle contains a kept bare contact or its opposite edge becomes bare by condition 2. Old bare edges are untouched. Thus the new triangles are exactly the specified remainder, and intrinsic safety continues to imply safety before the step. In particular a protected edge can never silently disappear, even if it loses every tip. This last provision is necessary for the return argument.

**Uniqueness.** A terminal subfamily is contained in every remainder starting from a superset of that subfamily with the same protections. Otherwise consider the first successful removal touching it. Its affected link component in the subfamily lies inside the tested component. Restrict $I$ to that smaller component. Independence and pins persist and every second triangle required there was still present. This contradicts terminality. Thus the final triangle family is unique and monotone under restriction of the starting family, with pins restricted to surviving edges. The final bare edges outside the protected set need not be unique.

Count only tips of target triangles left at termination. Inequality (1), the triple cover bound and the simultaneous intersection bound still hold, by deleting the counted tips in the final graph. This is a common residual family before either endpoint is returned. In the special case $U=\{z\}$ of section 3, **for each end there is a surviving target triangle $zab$ with a nonbipartite link component at all three vertices**. At $z$ there are no pins. At $a$ each pinned link vertex is a leaf joined just to $z$, since every protected edge was bare in $G[R]$. All such leaves in that component are on the same shore if it is bipartite. That shore would pass both tests. The argument at $b$ is identical. In particular $z$ cannot rely on an unrelated odd cycle elsewhere in its link.

The same three-vertex conclusion holds for a restored set $U$ whenever each protected edge has at most one tip there **and all pins in the tested component at an endpoint have that same tip**. Without this extra condition the endpoint obstruction may instead involve conflicting pins.

## 6. Why propagation is needed

Take two chordless odd cycles sharing just one edge. Attach a third odd cycle at a vertex of the first outside the second. All cycle positions are in $B$. Give every cycle edge except the shared one a private tip in $B$. Two independent points of $U$ see respectively all positions of the first and third cycles, and all positions of the second cycle. Neither sees any private tip.

The first row fails immediately on the third cycle. The second row initially has just a path of positive requirements around its odd cycle. Choose alternate vertices on this even-length path, excluding both ends, to pass. Fixing the first row activates the shared edge. Now the second row fails as well. All cycle lengths may be arbitrary odd numbers at least five. The graph is four-clique-free, as the position graph is triangle-free and all other points are independent. This example illustrates the component rule of section 1 only. In fact the private tips can be processed first in section 5 when nothing is protected. Their degree two excludes a first failure by the singleton deletion price.

**A surviving control.** On residues modulo 17 use differences $\pm1,\pm2,\pm4,\pm8$ and remove edges $\{0,2\},\{0,9\}$. Take $U=\{16\}$ and protect $\{0,1\}$. The checks verify four-clique exclusion, a unique tip 16 for the protected edge, and survival of all 62 triangles in both procedures. This is only a local test. A virtual pivot joined just to 0 and 1 would have degree two.

[Checks](forced_supports.py) exercise the propagation, the common output, terminal families and actual target covers. The unrestricted issue is whether the resulting supports can coexist at first-failure order. We have not excluded equality in the connectivity bound.
