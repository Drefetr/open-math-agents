# Shared marked cores · the effect of guard placement at zero free labels

Here is a ten-clause complement to [Zero](Zero.md). For the **first gain**, with no free labels, keeping the core guards inside the private layers gives exact price three. Adding a second set of guards at the outer level gives a two-edit repair on the same inner construction. We specify the placement in each statement. Neither host has the unedited pair premise.

## 1. Common cores and an actual route

Use [31 §§2–6](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md) and [Walk §§1–3](../36-synthesis/Walk.md). Take three disjoint marked cores. In each, for redundancy, use two copies of the forcing construction of 31 §2 identified on the root and the nine link points with their spokes and link edges. Make this identification **before** forming any selectors, and take one selector per resulting core per innermost sublayer. There are no edges between different interiors. Every clique meeting an interior lies in its copy, so the graph is K₄-free and has exactly the original root link. A terminal signing exists by repeating a signing on both copies.

The full link on the marked neighbours is the two five-cycles through 0 with cyclic signs $01010$ and $10101$ up to inversion, on **every** terminal signing. The extra bare neighbours add no clause. If spoke 0 has sign 0, the first cycle propagates a contradiction, and sign 1 fails on the second. Dropping one clause leaves a tree attached to an odd cycle. Give one adjacent pair on the cycle the equal sign opposite their edge and alternate on the remaining path, then properly alternate along the tree. Hence there are ten clauses, five of each sign, each removable. The three roots are independent. This proves the narrow pattern directly on the construction, with no inference from a subformula in a larger link.

Each link edge has two distinct opposite common neighbours in the surviving core. In each of the two copies separately, a missing opposite centre would allow switching the edge and extending over the root by removability, contradicting the noncolourability of that copy. The link itself is triangle-free, so the two centres are in separate interiors.

Make **two** Walk hosts at $g=0$ over the *same entire marked cores*, with separate selectors, switches, private classes and targets. Call these the inner hosts. In each include the guard on **every** nonedge of the surviving core, as in Walk §2. Write $W$ for that shared core after deleting the roots, $Y_i$ for the private portion of inner host $i$ and $J_i$ for its terminal side on $W\cup Y_i$. The safe cap of the inner host, including the cores and all three roots, is $k$. Each $J_i$ is blocked and admits no one-edit gain by Walk §3. The duplicated forcing interiors preserve its hypotheses, including the opposite centres.

Apply the padding and covering construction of [Zero §3](Zero.md) to each inner host. In those formulas $X_a$ is a Walk private sublayer, $V_a$ an inner class, and $b$ counts **only** $Y_i$, excluding $W$. All terminal private points are class points, sublayer points or targets, so the listed covers suffice. Even an inner guard target misses the private maximum used with it. Use full selector patterns as private defaults with the indicated substitutions at the additional rootless padding labels only. Choose the two enumerations so $E_0\cap E_1=\varnothing$.

Now install the outer construction of README §1 with $g=0$. In §§2–3 below there are **no outer targets seeing $W$**. All nonedges of $W$ already have two guards, one in each inner host. Section 4 adds the full outer guard set of Walk as well. In either case the one-class ambient bound uses one inner host including all roots and the core, and charges points of the other private layer as in README §1. With both or neither use the sum of both inner bounds. The cap $C=m+k$ is attained by an outer class and its private default. The covers are host-independent, each target misses the prescription paired with it, and adjacent class points have disjoint target and private contacts. Hence the outer edges are bare. The only triangles remain in the shared cores.

**Route check**, also for the augmented Walk example in [Covers §3](Covers.md). Before the last root padding let $h$ be the order. Install $10h$ additional targets per root with their class points. Defaults contain no marked vertices. The live points lie in the marked cores, and every surviving root is live by minimizing a noncolourable witness in its intact core, which becomes colourable on removal of that root. With $M$ marked degree into the live set and $B$ bare degree into the present remainder, every other live point has $M,B\le h$, while each surviving root has $B\ge10h$. Both the initial payment maximization $2M+4B$ and the adaptive maximization $3M+2B$ therefore choose roots. While another root would remain the initial trial fails, consumes no deletion and the adaptive trial makes one deletion. The last initial trial succeeds. This is the rule in [Trace19, adaptive_walk_route](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean) with the score identities in 31 §5. All routes delete the same three roots and stop, and the original host has no good signing.

## 2. Two edits confined to the surviving core

Under edits confined to $W$, any legal edited $J_i$ of independence at most $k$ is still blocked after up to two changes.

An insertion of a host nonedge is forbidden by its inner guard. An opposite link insertion has two present common neighbours by §1, so one other change cannot legalize it. Erasing a present link edge $xy$ gives two candidate independent sets of size $k+1$ in $J_i$. For each opposite centre $z$ take the full switch pattern, all group extras, the selector set of [31 §6](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md) for the triangle $xyz$ and the three points $x,y,z$. Complete with defaults on the other cores and an entire corresponding inner class. The only core points in this witness are $x,y,z$, and the sole original side edge was $xy$. An insertion inside $W$ other than $xy$ can spoil at most one such witness. Thus link edges stay fixed.

For changes of nonlink core pairs, the disjoint responses in Walk §1(3) still work on each innermost sublayer with $W$. In each core, [31 §4](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md) tests row independence on the intact link only. A response uses at most one core point or two endpoints of an opposite link edge. Insertions between different cores have already been excluded. Consequently a row meeting all inner tops would have to meet both inner classes. With no inner class edits their projections are the same singleton, and the inner target with the rest of one class and the opposite private prescription completes a missed top. This proves blockage.

## 3. No outer core contacts · exact price three

Let $K$ be any triangle-free edited old graph at cap $C$ with at most two changes. Suppose $R$ is a successful row. If $U_i$ is internally intact and has no edited contacts with $J_i$, the edited $J_i$ has rank at most $k$ by adjoining $U_i$. Whenever that edited $J_i$ is blocked, $R$ must meet $U_i$. We use this with zero or one inner edit by Walk §3, and with two core edits by §2.

Insertion within $U_i$ is impossible as in Zero §1. Consider insertions from $U_i$ into $J_i$.

* For an insertion $u_{i,t}y$ with $y\in Y_i$ the second edit is forced as in Zero §1. The opposite class $U_j$ is compulsory by the unchanged $J_j$, where $j=1-i$. If $U_i$ is missed, the same proof there gives a missed top. In its singleton case one can use a maximum in $J_j$ because outer targets miss $W$.
* For an insertion $u_{i,t}w$ with $w\in W$, the point $w$ has a neighbour $y$ in $B_{i,t}$ since that set already has size $k$ in $J_j$. Thus the second change must erase $u_{i,t}y$ or $wy$. This leaves $U_j$ compulsory by the zero- or one-edit bound on $J_j$. From any $u_{j,s}\in R$ the entire private $B_{j,s}$ is excluded from $R$, and $U_i\cup B_{j,s}$ is independent since the inserted edge ends in $W$. Hence $U_i$ too is compulsory.

If there is no such insertion, missing both classes would require two changes inside each $J_i$, hence both inside $W$, impossible by §2. Missing just $U_i$ would require two changes inside $J_i$. But then for any $u_{j,s}\in R$ its unchanged incidences into $B_{j,s}$ keep that prescription independent and disjoint from $R$. Again $U_i\cup B_{j,s}$ is a missed top.

When both classes occur in $R$, two cross erasures fail by the empty intersection in §1 and the exact test of README §3. With at most one cross erasure apply the both-classes proof of Zero §1. The diagonal and singleton-versus-double cases force two erasures at outer class points. This leaves both $J_i$ intact and, critically, the outer target used with a disjoint response has **no** core contacts. The distinct-singletons proof uses only private prescriptions. Thus all two-edit choices fail. Zero §2 gives a gain with three, proving exactness.

## 4. Adding all the outer guards restores a two-edit repair

Now include a further outer target for every nonedge of $W$, before computing the last padding size. The same empty intersection still rules out two cross erasures. The following repair uses a clause and two class-to-private erasures.

Fix a root $a$ and a sign $H$. On its link choose an opposite edge $xy$ and an assignment satisfying all clauses except this one. Let $S$ be the marked neighbours assigned to $H$. It is independent on $H$ and covers every opposite edge except $xy$. In inner host $i$ put
$$
 A_i=S\ \cup\ \{\text{all bare neighbours of }a\text{ in that inner host}\}.
$$
This is independent. Every independent $k$-set of $J_i$ missing $A_i$ must contain $x,y$. Otherwise it could take $a$ safely in the inner host since the only possible link edge in its trace is $xy$. This is the removable-clause argument of 31 §1.

By the specified defaults, $A_i$ meets $D_i$ in **exactly one point** $v_i$, the marker of $a$ in the default sublayer of inner host $i$. Indeed the full pattern takes markers and group extras but no proper pattern sets, the inner class has no root contacts and the substituted targets are rootless. The original inner root targets belong to $A_i$ and were not used for these substitutions.

Use a guard $z_t$ at $x$ and a point in a different core. Erase $u_{1-i,t}v_i$ for $i=0,1$. Give the new vertex the row
$$
 \{u_{0,t},u_{1,t}\}\cup A_0\cup A_1.
$$
The marked part $S$ is common, all other inner row points in different hosts miss one another, and the only class conflicts were erased. This is an independent row. No auxiliary charges are changed, since $t$ is nonauxiliary. With the new vertex and just $U_i$ represented, label $t$ is absent. If $z_t$ is absent too there is a spare. Otherwise $x$ is forbidden, so the part on $J_i$ missing $A_i$ has size at most $k-1$. All other counts follow from README §1. The two edits suffice even though the predecessor protocol fails. This is precisely where a guard can invalidate a converse using an arbitrary disjoint response on a shared core.
