# Two limits of local tests

These are explicit constructions, with full comparisons. Neither is asserted to be at a first failing order. The first treats arbitrary attachments. The second attains the degree bound of [Wheel §2](Wheel.md) in the erasure tests, including actual maximum-set survival.

Use the seed of [37, Obstruction §2](https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Obstruction.md). Namely take an edge-minimal noncolourable $K_4$-free graph $F$ without isolates. Every edge has at least two triangles (otherwise extend a signing after removing it). No nonempty partial signing splits every touched triangle, since one could sign the graph with its support erased and extend by that partial signing. Attaching a fresh $F$ on an existing edge means identifying that edge only. It creates no triangle crossing the two interiors.

## 1. Arbitrarily separated private witnesses

Prescribe any connected odd unicyclic graph of maximum degree at most three with cycle length at least five. These include all abstract shapes allowed here since the triangle incidence graph has girth at least eight. Start with a wheel on the indicated cycle. For a child off a wheel triangle attach a fresh vertex to the two ends of its rim edge. Continue recursively on the two new edges of each new triangle as required by the children. On every exposed edge, meaning one still used just once, attach a fresh $F$. This defines a core on $q$ points with $r$ triangles and $m$ edges. Only the intended triangles arise before the copies are added. Every exposed edge becomes of multiplicity at least three. The designated double-edge component is exactly the prescribed graph. All edges are thick.

A partial signing vanishes on all copies. Working from the leaves upward forces zero on all tree edges in the double-edge component. The remaining spokes must alternate or vanish, so all vanish. Thus the entire core is rigid in this sense.

Fix any positive integer $h$. Give every core vertex a private marker joined just to it for now. Give each triangle one leaf seeing its three markers. Arrange the leaves in a full binary tree. At each internal node put a separate $K_{h,h}$, its shores seeing respectively every leaf in the left and right subtrees. The tree itself contributes no edges. Call this graph $J$. All noncore edges are bare. Set $s=q+h(r-1)$.

A bare-free set uses at most $q$ core-marker points. If it selects $j>0$ leaves, exactly $j-1$ internal nodes see both child subtrees occupied, by suppressing unary nodes in the spanned tree. At those nodes neither shore is available. Thus it has size at most $s+j-h(j-1)\le s+1$. Equality at $s+1$ requires every core-marker pair occupied and therefore every triangle of a selected leaf present. With no leaf the bound is $s$, attained by the markers and one shore per node. This proves exact cap $s$. For each triangle there is a private witness using its three points, all other markers, its leaf and one compatible shore per node. Conversely **every** private witness uses just its triangle's leaf and a full shore per node. Two such witnesses for distinct triangles take opposite shores at the lowest common ancestor and different leaves. They differ by at least $h+1$ points **in each direction outside the entire core**.

One can impose the guard conditions of 37. For a prescribed budget $b_0$ list maximal independent sets of $J$ covering all singletons and nonedges, each repeated at least $m+b_0+1$ times. Make independent classes $U,I$ of the resulting size $a$, completely joined to each other. Each $U$ point sees its listed set in $J$, and $I$ misses $J$. All new edges are bare. The resulting graph has diameter two by coverage and maximality. Its cap is $C=s+a$. Each private witness must take $s+1$ points of $J$ and all of $I$, since all of $U$ would exclude $J$. Thus separation persists.

No reduction of the marked count preserving cap can erase at most $b_0$ old bare adjacencies. Indeed every nonedge within $J\cup I$ has at least $m+b_0+1$ common bare neighbours in $U$. Insertion after such losses would by itself force more than $m$ marks. So in each displayed witness with $I$ only its triangle edges are possible. Each triple must survive or contain a retained bare edge. Assign minus to erased core edges and plus to retained ones now bare. Every touched triangle must be split, contradicting rigidity if marks decrease.

The order is $2C+r$. Taking $a$ large enough for $C\ge2r$, use $r$ disjoint pentagons and $C-2r$ edges for the comparison.

## 2. Sharpness at five exterior marked contacts

We construct an unguarded example with a pentagonal link at $s$, one bare neighbour $b$, and $k_i=5$ at every rim label. Use subscripts modulo five. In the exterior take disjoint pairs $W_i=\{u_i,v_i\}$ and points $p_i$. Join label $i$ to exactly
$$
 F_i=W_{i-1}\cup W_i\cup\{p_i\}
$$
there. Insert all four edges between $W_{i-1},W_i$ except $u_{i-1}u_i$, and join $p_i$ to $u_{i-1},u_i$. Thus each exterior link is a pentagon, and the exterior itself has no triangle yet. Glue **three** fresh copies of $F$ along each exterior pentagon edge. This finishes a core on $q$ vertices. Its only triangles outside the copies are the wheel triangles, the two exterior tips per rim edge, and the triangles on a label and an exterior pentagon edge of that label. It is $K_4$-free with all edges thick. Partial signings vanish first on the copies, then on the exterior spokes by the odd pentagons, then on the rim edges by their exterior tips, then on the wheel spokes. In particular this example respects the full weighted rank test.

### Selector with deletion tolerance

Use the graph $A$ on the residues modulo 35 with steps $\pm8,\pm12,\pm14,\pm17$. Its triangle-freeness and independence cap eight are [59, Circulants.lean, thirtyFive_good](https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Circulants.lean). Let $D=N_A(0)$, with $D_+=\{8,12,14,17\}$ and $D_-=-D_+$. A module is a fresh $A-0$. It supplies at most eight independent points, at most seven when $D$ is forbidden (return zero). Use the following disjoint choices within each line.

| Forbidden | Choices |
|---|---|
| None | Four intervals of length eight starting at 1, 9, 17, 25 |
| $D_-$ | $\{1,\ldots,8\}$, $\{9,10,12,14,15,16,19,25\}$, $\{11,13,17,20,22,24,26,33\}$ |
| $D_+$ | Negate the preceding choices modulo 35 |
| $D$ | $\{1,\ldots,7\}$, $\{9,10,11,13,15,16,20\}$, $\{19,22,24,25,26,28,29\}$ |

Take three leaves per core triangle, $r$ leaves in all. For each core point $v\ne s$ give it a module. Both $v$ and every leaf for a triangle containing $v$ see $D$ there. For $s$ instead use just the neighbour $b$, adjacent also to each leaf for a triangle containing $s$. Again put the leaves in a full binary tree, with one module per internal node. All left descendants see $D_+$ and all right descendants see $D_-$ there. No other edges are added. All noncore edges are bare by independence of $D$, the separate modules and absence of direct core-leaf contacts.

Put $t=q+r-2$. There are $t$ modules. The order is $35t+3$ and the exact cap is $C=8t+1$. Indeed each vertex and its module contribute at most eight, and $s,b$ contribute at most one. For $j>0$ leaves, the $j-1$ branching nodes cost at least one each, giving a possible gain of one. In a safe set any selected leaf demands a triangle with at least one vertex absent. That vertex's group loses another unit. With no leaves take $b$ and eight per module. Each triangle has a private witness by selecting its leaf and that triangle, taking seven per selected ordinary vertex's module, eight per other module with the appropriate side avoided, and $b$ if $s$ is absent. Only the triangle edges occur within the witness. Thus even arbitrary edge erasures cannot lower the marked count at cap $C$, by the same partial-signing argument as in §1.

There is a full comparison. Take $t$ disjoint copies of $A$. At a point $v$ add three points $a,c,w$ and just $ac,cw,wv$ and all contacts from $a$ to $N(v)$. This is triangle-free. Using two new points requires $a,w$, in which case the old part can take $v$ instead of $w$. This gives independence at most $8t+1$.

### The actual restrictions

Use $P=V(G)\setminus N[s]$ and $Q=G[(P\setminus Y)\cup J]$ for retained rim labels $J$ and $Y\subseteq P$. With just an independent pair retained and $Y$ empty the cap is $C-1$ by returning $s$. Even after **any three further deletions** there is an independent $(C-1)$-set by using eight per module and no leaves.

For **every** $|J|-|Y|\ge3$, even arbitrary edge erasures from $Q$ cannot produce cap $C-1$. Here $|Y|\le2$. For every surviving core triangle, take its three labels and a surviving one of its three leaves. Use the same module choices as for a private witness, losing just the $s,b$ contribution. The table guarantees availability after two deletions. This gives $C$ points inducing just the triangle. For each retained rim edge use the same prescription for its wheel triangle, omitting the deleted $s$ and taking neither $s$ nor $b$. These $C$ points induce just the rim edge. Thus a successful erasure would have to retain every rim edge as bare and pay every destroyed core triangle internally. Sign erased edges minus and retained newly bare edges plus (already bare ones may stay unsigned). Every touched surviving triangle must be split. In particular unedited $Q$ has an intrinsic $C$-set since a retained rim edge always has an exterior tip unless both were deleted, and two deletions require the full rim.

Every surviving exterior pentagon edge still has an intact copy of $F$, so has zero sign. Hence at label $i$ the signs on surviving exterior spokes must be opposite along every surviving pentagon edge, allowing two zeros. Every surviving $W_i$ point on a retained rim edge must have a negative spoke to one of its ends.

### Exhaustion of the payments

An index $i$ with no deletion in $F_i$ has all spokes blank by oddness. Thus touched indices must cover the retained rim edges. Deleting both points of a pair touches both ends. A single deletion touches at most two consecutive indices.

With exactly one deletion at an index, made in one pair, the four remaining spokes form a path. To pay the full other pair at this index the deletion must be the $u$ point and the surviving $v$ is positive. Conversely after deleting that $u$, making the surviving $v$ negative puts the whole other pair positive. Both statements follow along the path.

* Three labels give a rim edge and allow no deletion.
* Four give a four-vertex path and at most one deletion. Only a deletion in its middle pair can touch a cover. Both middle labels must pay their outer pairs, leaving the middle $v$ positive twice.
* Five need a cover of the pentagon. With two deletions, the only possible covers come from one pair and the opposite singleton $p_i$, or from two vertex-disjoint rim edges' pairs. In the first case both ends of the damaged pair must pay their intact outer pairs, giving the same contradiction. In the second, the two neighbours of the untouched label must pay in full toward it. Thus both deletions were $u$ points and the two surviving $v$ points are positive at those neighbours. The two inner labels must pay the surviving $v$ points. This makes the intact pair between them positive at both ends.

This proves the claimed obstruction without a search assumption. It is sharp for the contact bound and for the specified batch tests. Insertions, the first-failure order and global marked minimality remain outside this example.

### Finite replay

From the repository root run

~~~sh
node RamseyRelative/Parallel/64-thick/check.mjs
~~~

The dependency-free program checks the four families by residue differences and enumerates all ternary assignments of exterior spokes consistent with the surviving pentagon edges, including blank components. It checks 211 cases (10, 80, 121 by rim size) and finds zero payments. Holes outside the fifteen displayed exterior labels only spend budget. The second implementation builds the links from the pair definition and enumerates unions of negative shores by bit masks. It also finds zero payments in the 211 cases. The argument above is a separate paper exhaustion. The graph $F$ is only an existence input to the paper construction. The program does not enumerate its interiors or reprove 59.
