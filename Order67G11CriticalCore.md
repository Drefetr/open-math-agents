# Critical triangle-Ramsey cores on at least 21 vertices and 88 edges

This note follows revision [a636665edd9e88b9f605a73c51fa80fb5a94bba5](https://github.com/Drefetr/open-math-agents/commit/a636665edd9e88b9f605a73c51fa80fb5a94bba5). Lean names below are in `Erdos151.Order67.G11Core` unless another namespace is given.

## Statement and scope

A **good colouring** assigns red or blue to each edge, with no monochromatic triangle. The [Lean definition](RootedSpokeExtension.lean) uses a symmetric Boolean function on pairs. Its values on nonedges do not matter. A **bare edge** of a host graph $G$ lies in no triangle of $G$. The marked graph $M$ consists of its remaining edges. These definitions use the [original labels](Order67Generalisation12LabelledLuna.lean).

For any finite $K_4$-free $G$ on `Fin n` whose marked graph has no good colouring, [`exists_critical`](Order67G11CoreFacts.lean) gives a single subgraph $Q\subseteq M$ satisfying `Critical G Q`. It has no good colouring, but every proper edge subgraph does. The [active vertices](Order67Generalisation11CoreOrderFourteen.lean) are those of positive degree in $Q$. Isolated vertices remain in the ambient type. Write

$$
A=\operatorname{active}(Q),\qquad t=|A|,\qquad m=|E(Q)|,\qquad
e=\sum_{x\in A}(d_Q(x)-8)=2m-8t.
$$

The main conclusions are **$t\ge21$, $e\ge8$ and $m\ge88$**. They need no order-67 hypothesis, safe-set cap or bound on the number of high vertices. In particular every finite $K_4$-free graph with no good colouring contains such a core. Deleting bare edges changes no triangles, and any good colouring of the marked graph would extend by arbitrary colours on those edges.

| Declaration | Conclusion for `core : Critical G Q` |
|---|---|
| [`Critical.twenty_one`](Order67G11CoreSizeTwentyOne.lean) | $21\le t$ |
| [`Critical.excess_density`](Order67G11CoreEight.lean) | If $d_Q(x)\le40$ for each $x\in A$, then $398t\le48(2m)$, equivalently $14t\le48e$ |
| [`Critical.excess_eight`](Order67G11CoreEight.lean) | $8t+8\le2m$, without a degree ceiling |
| [`Critical.eighty_eight`](Order67G11CoreEight.lean) | $88\le m$ |

The [`Critical` record](Order67G11CoreFacts.lean) includes preliminary bounds $t\ge15$, $m\ge61$, minimum active degree eight, some vertex of degree at least nine, and two distinct common neighbours for every edge. These are conclusions of the construction. It uses [edge minimality and the degree bound](Order67Generalisation14MinimalCore.lean), [the fifteen-vertex and 61-edge lemmas](Order67Generalisation14FifteenCore.lean) and [`two_triangles_of_minimal`](Order67Generalisation14CoreTriangles.lean). Neither 21 nor 88 is an external numerical input.

## Why twenty active vertices cannot suffice

Fix an active vertex $v$. Put $L=N_Q(v)$ and $R=A\setminus(L\cup\{v\})$. The link $Q[L]$ is triangle-free. If $Q[R]$ were triangle-free too, one could colour the spokes at $v$ red, edges internal to either class blue, and crossing edges red. Hence $R$ contains a triangle. See [`good_after_one`](Order67G11CoreSize.lean).

**Extending a colouring from the remainder.** The finite test seeks a function $p$ on positions representing $R$. A position may point to itself. An internal edge $xy$ is red if $p(x)=y$ or $p(y)=x$, and blue otherwise. The test checks that each triangle has both colours. For each blue edge whose ends both point away from themselves it also requires

$$
p(x)=p(y)\quad\text{or}\quad x\sim p(y)\quad\text{or}\quad y\sim p(x).
$$

Keep the red spokes at $v$ and blue edges inside $L$. Colour a crossing edge $xz$, $x\in R$, $z\in L$, blue exactly when $x\sim p(x)\sim z$. For a triangle with one vertex in $R$, two blue crossing edges would create a $K_4$ with the pointer target. With two vertices in $R$, a red internal edge forces a blue crossing edge. If all three edges were blue, the displayed condition would supply a common neighbour of the triangle, again creating a $K_4$. [`good_of_oriented_remainder`](Order67G11CoreSizePull.lean) and [`good_of_ten`](Order67G11CoreSizeTenBridge.lean) make this work even with padded listings, by choosing a representative position for each real vertex and interpreting targets in $Q$.

The search fixes a triangle and maximizes an adjacency code over the admissible listings. Each branch asks about an edge. A rejection by relabelling supplies a permutation giving a strictly better code. Other leaves exhibit a forbidden $K_4$, certify the colouring conditions, or prove the specific inequalities used below. The [eight-position](Order67G11CoreSizeEightSound.lean), [nine-position](Order67G11CoreSizeNineSound.lean) and [ten-position](Order67G11CoreSizeTenSound.lean) `canonical_sound` theorems justify the branches for every graph matching the partial decisions. In the last search, [`Ten.orient_sound`](Order67G11CoreSizeTenOrient.lean) translates packed bit tests into the two colouring conditions.

**At most eight positions.** Every remainder of size at most eight admits the extension, by [`Critical.size_of_eight`](Order67G11CoreSizeEightBridge.lean). Thus $t\ge d_Q(v)+10$ for every vertex, and $t\ge19$ since some vertex has degree at least nine. These are [`Critical.degree_add_ten` and `Critical.nineteen`](Order67G11CoreSizeNineteen.lean).

**The crossing bound.** Every independent set misses at least four neighbours of any active vertex $x$, by [`Critical.unselected_ge_four_of_indep`](Order67G11CoreCover.lean). Otherwise remove the spokes at $x$ and colour the rest by minimality. If the at most three missed vertices span at most one edge, colour their spokes opposite to that edge and all other spokes the other colour. In the remaining case they form a three-vertex path. Its centre cannot be adjacent in the link to a selected neighbour, since that neighbour needs two link neighbours and the link is triangle-free. The link is then bipartite and the spokes can again be restored. Applying the lemma to $N_Q(x)\cap L$, independent for $x\in L$, shows that each $x\in L$ has at least three neighbours in $R$ besides the neighbour $v$ outside $L$.

**Nineteen vertices.** All degrees are at most nine. Parity gives a degree-eight vertex. Some degree-nine vertex $v$ misses such a vertex. Otherwise every degree-eight vertex sees all degree-nine vertices, yet the nine vertices of $R$ for any degree-nine root would all have degree nine. Now $|L|=|R|=9$. If $Q[R]$ had minimum degree six, it could send at most $8\cdot3+2=26$ edges to $L$, contradicting the crossing bound of 27. This is [`Critical.sparse_nine`](Order67G11CoreSizeNineSparse.lean). It eliminates the minimum-degree-six exception in the nine-position test, proving [`Critical.twenty`](Order67G11CoreSizeTwenty.lean) via [`Critical.size_of_nine`](Order67G11CoreSizeNineBridge.lean).

**Twenty vertices.** For every vertex of degree at least nine, the degree is nine or ten. Use $R$ when it has ten vertices and append $v$ as an isolated position when it has nine. Because an extension is impossible, [`Critical.size_of_ten`](Order67G11CoreSizeTenBridge.lean) forces the [`Ten.Obstruction`](Order67G11CoreSizeTenSurface.lean) inequalities at **every** such root. At most one position has internal degree below five. The sum of internal degrees plus bonuses is at least 64. A position gets one bonus if it is isolated or has two distinct partners, each nonadjacent to it and sharing at least six internal neighbours with it.

A real remainder vertex cannot be isolated there. Its neighbourhood would be contained in $N_Q(v)$, so a colouring after deleting its spokes could be extended by copying the colours at $v$. A vertex with two partners must have degree eight in $Q$. Otherwise take that vertex as the new root. Both partners are in its remainder and each has at most $10-6=4$ neighbours there. This violates the first obstruction inequality. This change of root is the point of [`Ten.peer_light`](Order67G11CoreSizeTenSurface.lean).

Take a maximum-degree root of degree $\Delta$. Each real position can account for its internal degree, bonus and crossing edges within $\Delta$ units. For a padded root position its one bonus leaves nine additional units unused. Summing gives

$$
64+3\Delta+9\,\mathbf 1_{\Delta=10}\le10\Delta .
$$

For $\Delta=9$ this asks for $91\le90$, and for $\Delta=10$ it asks for $103\le100$. This is [`Ten.impossible`](Order67G11CoreSizeTenCross.lean), completing the order bound.

## Why the degree excess is at least eight

Write $c(x,y)=|N_Q(x)\cap N_Q(y)|$ and $s(x)=\sum_{y\sim x}c(x,y)$. Thus $s(x)$ is twice the number of edges in the link of $x$. Let $\tau$ count triangles of $Q$. The key lower bound is [`Excess.score_total`](Order67G11CoreExcessBase.lean),

$$
\sum_{x\in A}s(x)=6\tau,\qquad \tau\ge m.
$$

To see the inequality, form the rational incidence matrix with triangles as rows and edges as columns. If a nonzero vector were in its kernel, choose an edge with nonzero coordinate and colour the graph without that edge by minimality. Colour all edges with nonzero coordinates by sign and keep the old colours on zero coordinates. Every triangle meeting the support has both signs since its entries sum to zero. Every other triangle retains both colours. This contradicts criticality, proving column independence. The formal argument is [`OMA.restricted_row_density` and `OMA.ramsey_core_incident_triangle_count`](Order67Generalisation14DegreeEightProof.lean), specialized to all vertices.

Call an active vertex **light** if it has degree eight in $Q$, and **heavy** if it has degree at least nine in $Q$. The high vertices counted by `Order67.highCount` use a different degree, namely the bare degree in $G$.

### What the link checks prove

The link of a vertex of degree eight or nine is triangle-free, has minimum degree at least two, and cannot be made bipartite by removing at most one edge. The last property is [`Critical.not_near`](Order67G11ActiveFourBridge.lean). Given such a bipartition one could restore the spokes with opposite colours on the two parts, choosing the orientation to avoid the possible exceptional edge's colour.

The [link decision trees](Order67G11CoreExcessCheck.lean) branch on adjacency and check rejections by relabelling, triangles, low degree, or a bipartition with at most one exception. [`Excess.full_sound`](Order67G11CoreExcessSound.lean) and [`Eight.verified_chart`](Order67G11CoreEightCover.lean) put an actual neighbourhood in a surviving row, with a bijection preserving all link edges. The [additional checks](Order67G11CoreEightData.lean) cover seven codes at degree eight and 61 at degree nine, testing every assignment of heavy and light labels in each row. This is coverage of the surviving codes. The proof does not require the codes to be pairwise nonisomorphic.

Every edge incident to a light endpoint has codegree at most four, and an edge joining two light endpoints has codegree at most three. See [`Eight.cap` and `Eight.lowcap`](Order67G11CoreEightTransfer.lean). Another restriction is essential. **Two light vertices joined by an edge cannot have two distinct light common neighbours.** These four vertices would form a diamond, since the two common neighbours cannot be adjacent.

Here is how [`Critical.no_all_light_diamond`](Order67G11CoreDiamond.lean) handles the exterior of that diamond.

1. Fix a good colouring of the exterior by minimality. At each diamond vertex, the seven possible degree-eight link codes control the choices of colours on the spokes to exterior vertices. The [local test](Order67G11CoreDiamondCheck.lean) enumerates colours on the exterior link edges and keeps spoke assignments avoiding a monochromatic triangle with two exterior vertices.
2. Along the central edge there is at most one exterior common neighbour. Along each of the four other internal edges there are at most two. For two positions, both ends use the same [ordering of the common neighbours](Order67G11CoreDiamondPorts.lean). Bits for absent neighbours are free. A single spoke assignment at a vertex must satisfy all its recorded bits together, including when one exterior neighbour participates in several triangles.
3. [`Diamond.get_center` and `Diamond.get_leaf`](Order67G11CoreDiamondAssign.lean) give realizable choices for the fixed exterior colouring. The checked combination of the four choices supplies colours for all five internal edges, testing the two internal triangles and every triangle with one exterior vertex. [`Diamond.assemble`](Order67G11CoreDiamondColour.lean) restores a good colouring of the whole graph.

Consequently in a light vertex's link the light neighbours induce maximum degree at most one. The [`Six.light_bound`](Order67G11CoreSixLocal.lean) test then gives at least two heavy neighbours and $s(x)\le16+2k(x)$, where $k(x)$ counts heavy neighbours.

### Balancing the triangle counts

For each heavy-light edge $hx$ assign a fee $F(h,x)$ of two if $c(h,x)=2$ and four otherwise. Define $P(h,x)$ to count light vertices $y$ forming a triangle $hxy$ for which

$$
(c(x,h)=4)\ \Longleftrightarrow\ (c(x,y)=3).
$$

Set both quantities to zero on all other ordered pairs. The [definitions and transfers](Order67G11CoreEightTransfer.lean) are `Eight.fee`, `Eight.unitCost` and `Eight.paid`. For a triangle with one heavy vertex and exactly one of its two heavy-light edges of codegree four, at least one light endpoint contributes a unit. The codegree of the light-light edge decides which one, as proved by [`Eight.one_pair`](Order67G11CoreEightHigh.lean).

The [finite inequalities](Order67G11CoreEightCheck.lean) apply to these same fees and payments by [`Eight.at_light` and `Eight.at_nine`](Order67G11CoreEightLocal.lean). For a light vertex $x$ they give

$$
2s(x)+\sum_h P(h,x)\le34+\sum_h F(h,x).
$$

For a degree-nine vertex $h$ they give

$$
2s(h)+\sum_x F(h,x)\le88+\sum_x P(h,x).
$$

For degree $10\le d\le40$, Mantel's inequality in the link gives $2s(h)\le d^2$. The fees total at most $4d$, and $(d-10)(d-40)\le0$ gives $d^2+4d\le34+54(d-8)$. Since $88=34+54$, summing all three cases cancels each fee and payment once on each side. [`Eight.rank_bound`](Order67G11CoreEightTotal.lean) gives

$$
48t+6e=12m\le12\tau=2\sum_x s(x)\le34t+54e,
\qquad 14t\le48e.
$$

This derivation assumes maximum degree at most 40. If $e<8$, nonnegativity of each $d_Q(x)-8$ already gives $d_Q(x)\le15$. Parity gives $e\le6$, so $14t\ge294>288\ge48e$, a contradiction. Therefore [`Critical.excess_eight`](Order67G11CoreEight.lean) holds at every order, and $m=4t+e/2\ge88$.

**Earlier bounds.** The [85-edge bound](Order67G11CoreSizeTwentyOne.lean) needs only $t\ge21$ and a vertex of degree at least nine. [`Critical.eighty_six`](Order67G11CoreExcess.lean) uses the separate exclusion of excess two at order 21, including the cases of adjacent and nonadjacent degree-nine vertices. [`Critical.eighty_seven`](Order67G11CoreSix.lean) uses the [uniform excess-six argument](Order67G11CoreSixTotal.lean) from the light-neighbour bound, $s(h)\le32$ at degree nine and the triangle incidence lower bound. The 88-edge proof uses the finer balance above. These earlier edge conclusions are not numerical premises of the final theorem.

## From one active support to the live set

For a set $R$ of remaining vertices, [`live G R`](Order67G11Live.lean) is the union of $A(Q)$ over all `Critical G Q` with $A(Q)\subseteq R$. Write $L$ for this union and reuse $t=|L|$ and $e=2|E(M[L])|-8t$ for the residual state. This excess counts **all** internal marked edges once in the graph, including edges that occur in several cores. The union can be larger than any one support. All vertices have internal degree at least eight. If $L$ is empty, `good_of_live_empty` gives a good colouring of $M[R]$ for $K_4$-free $G$. Marks are inherited throughout.

For nonempty $L$, [`live_minimum_eight`](Order67G11LiveEight.lean) gives $t\ge21$ and $e\ge8$ by summing on a single contained support. The remaining vertices contribute nonnegative excess. Let $u$ count vertices in the **initial** live union with at least nine marked neighbours in the whole host. Each vertex of degree eight in $M[L]$ has exactly the neighbours of any witnessing core there, hence at least two neighbours of internal degree at least nine. If $h$ vertices have internal degree at least nine, then $2(t-h)\le8h+e$ and $h\le u$. This gives [`LiveEight.dense`](Order67G11LiveEightDense.lean), exported as [`live_dense_eight`](Order67G11LiveEight.lean), with $2t\le10u+e$.

Suppose a restriction loses $c$ live vertices, including $x$, whose degree in $M[L]$ is $8+q$. Let $e'$ be the new live excess. The [exact loss](Order67G11LiveEightBase.lean) equals the sum of old excesses on the lost set plus the number of marked edges across the cut. If a witnessing core at $x$ disappears entirely, its excess supplies eight. Otherwise the cut splits that core and [`Critical.cut_eight`](Order67G11CoreCut.lean) supplies eight crossing edges. For $c<21$ only the latter case is possible. Also, if the lost set spans $a$ marked edges and has old excess sum $s$, the loss is $8c+2s-2a$. Here $s\ge q$ and Turán's bound gives $a\le\lfloor c^2/3\rfloor$. Thus [`live_restrict_eight` and `live_drop_eight`](Order67G11LiveEight.lean) give

$$
e-e'\ \ge\
\begin{cases}
\max\{8+q,\ 8c+2q-2\lfloor c^2/3\rfloor\}, & c<21,\\
8, & c\ge21 .
\end{cases}
$$

If $e<16$, restrict to a surviving core's support. Losing even one live vertex would cost eight and leave at least eight. So every surviving support equals $L$, though the edge sets need not agree. Its core has maximum degree at most $8+e\le23$. Apply `Critical.excess_density` there and use $Q\subseteq M[L]$. This proves [`live_coincide_eight` and `live_density_eight`](Order67G11LiveEight.lean), with the [coincidence argument](Order67G11LiveEightCoincide.lean) giving the precise alternative

$$
14t\le48e\quad\text{or}\quad e\ge16.
$$

For $t\le44$ the second alternative also implies the first.

## Use in the 23-high cutoff

In a $K_4$-free 67-vertex counterexample, [safe sets](Order67Reduction.lean) have size at most 13. Each neighbourhood is safe, so every degree is at most 13. A live vertex has at least eight marked neighbours and therefore at most five bare neighbours. With exactly 23 vertices of bare degree at least six, at most 44 vertices are live.

* [`G11.TwentyThree.pool_checked_table_sound`](Order67G11TwentyThreeTables.lean) uses the 21-vertex conclusion in the noncolourable branch of the weighted child bounds. A critical support supplies at least 21 vertices of marked degree at least eight. The colourable branch uses the [proved triangle-free floors](Order67G11TriangleTwelveCoverage.lean).
* For the original graph, [`G11.TwentyThree.marked_noncolourable`](Order67G11TwentyThreeColour.lean) supplies noncolourability, hence a nonempty live set. [`Flow.eligibility`](Order67G11FlowLegal.lean) uses the stronger excess and density bounds. The initial `poolExcess` counts excess marked degree into the whole graph on the initial live vertices. It bounds the initial internal `liveExcess` from above. The [physical recurrence](Order67G11FlowPath.lean) charges the same vertex that forces the loss and ends with the [colourable residual bound](Order67G11LeafWidth.lean).
* [`G11.TwentyThree.one_requirement`](Order67G11TwentyThreeReduction.lean) treats initial `poolEnergy` at least 78 directly and otherwise uses the certified deletion cover. [`G11.TwentyThree.exclude67`](Order67G11TwentyThree.lean) closes the alternatives. The same file joins the earlier cutoff and gives `safe_fourteen_of_at_most_twenty_three_high` and `transversal_of_at_most_twenty_three_high`. These declarations take $K_4$-freeness and the original high-count bound. The separate G15 research proposal is not an input.

## Finite evidence and regeneration

The decision trees and local inequalities are Lean data with proofs by kernel reduction. Their semantic uses require the graph-to-code and colouring arguments above. Python replay checks the data and arithmetic independently of Lean elaboration. It does not establish those graph implications.

| Data | Script |
|---|---|
| Seven-position preliminary search, eight- and nine-position remainders | [CoreSize](Order67G11CoreSize.py), [CoreSizeEight](Order67G11CoreSizeEight.py), [CoreSizeNine](Order67G11CoreSizeNine.py) |
| Ten-position remainder and its [assembled plan](Order67G11CoreSizeTenData.lean) | [CoreSizeTen](Order67G11CoreSizeTen.py) |
| Link trees for degrees eight and nine | [CoreExcess](Order67G11CoreExcess.py) |
| Exterior colourings and compatible diamond states | [CoreDiamond](Order67G11CoreDiamond.py) |
| Coverage of all surviving link codes and their degree labels | [CoreEight](Order67G11CoreEight.py) |

Run each listed script without arguments to compare against the committed data, with Python assertions enabled. The `--write` flag regenerates the corresponding Lean files. [CoreSizeTen](Order67G11CoreSizeTen.py) defaults to replaying the archived Lean literals with the Python standard library. Its `--search` mode reruns the enumeration with Clang or GCC, also used by `--write` unless a binary tree is supplied. The [additional degree checks](Order67G11CoreSixData.lean) reuse the link trees directly. The H23 [price replay](Order67G11TwentyThreeTables.py), [deletion replay](Order67G11FlowCheck.py) and [population replay](Order67G11TwentyThreeVerify.py) are separate from the critical-graph certificates.
