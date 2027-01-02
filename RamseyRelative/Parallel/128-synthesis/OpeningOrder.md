# Ordering the genuine witnesses or isolating a simultaneous obstruction

[TemplateForcing](TemplateForcing.md) left a timing problem. A genuine maximum can use an edge losing all support in the initial opening. Here we choose **which roots to open**. Either there is an order in which every root has a forced component justified by genuine maxima using only exterior and earlier support, or a single residual pool has both of the following properties.

* Every proper cut has a genuine maximum requiring support from across the cut. At each individual root there is such a maximum where that root is the last supplier.
* After the whole residual pool is opened, the remaining simultaneous gains defeat every compatible triangle-free template. With disjoint rows they need more than $M(h)$ participating labels if the shallowest dangerous deficit is $h$.

The two conditions use one graph and the same row choices. The initial order certifies a component per root. Section 5 strengthens this to a choice between genuine forcing of **every marked spoke** and a residual obstruction allowing partial rows. Section 6 gives a family where the second alternative has an exact Ramsey threshold.

## 1. One exterior and a monotone test

Fix a four-clique-free $G$ of safe rank $C$ minimizing marks at its order and cap. Safety excludes triangles and bare edges. Take any independent pool $I$ of marked vertices, with $W=V(G)-I$. Write $B_i$ for the originally bare neighbours of $i$, and $L_i=G[N_G(i)]$. A row at $i$ is an independent subset of $L_i$ containing $B_i$. Such rows exist since $B_i$ consists of isolates. All lie in $W$.

For $P\subseteq I$ call $S\subseteq W$ live at $P$ if it is safe in $G-P$. Equivalently it contains no triangle and every edge inside it has an original tip outside $P$. This test uses tips in $I-P$ even though those roots are not in $S$. For any originally safe $S$ put
$$
 O(S)=\{i\in I:S\cap B_i=\varnothing,\ E(L_i[S\cap N(i)])=\varnothing\},
 \qquad d(S)=C-|S|-|O(S)|.
$$
The roots in $O(S)$ can be returned together, so $d(S)\ge0$. At zero deficit $T=S\cup O(S)$ is an actual original maximum. If $S$ is live at $P$ and $i\in P-O(S)$ then $T$ is intrinsically safe in $G-i$ as well. Indeed edges of $T$ incident to roots cannot have tip $i$ by independence, and the exterior edges retain support.

For $i\in P$ test whether some row at $i$ hits every live $S$ at $P$ with $d(S)=0$ and $i\notin O(S)$. Call $P$ feasible if each of its roots passes. This is a separate choice per root. The empty set is feasible. A passing root keeps passing if $P$ grows, because liveness can only decrease.

Start at $I$. Remove any failing root from $P$, restoring its full original contacts for the next test. No feasible subset of the current pool can contain that root. Thus the terminal set is the unique largest feasible subset, independent of order. This is a finite selection test, without a claim of efficient maximum enumeration.

If the terminal set is empty, each removal has genuine witnesses on the exterior with just the previously restored roots available for support. In fact ignore the already hit selections meeting $B_i$ and choose **any** one blocking link edge in each remaining selection. No independent row covers the chosen pairs, since it would hit all the selections. The local lemma of [ForcedRows §2](ForcedRows.md#2-the-local-problem-at-a-tentative-active-set-d) therefore forces a nontrivial component: otherwise its simultaneous bare orientations would cover the pairs. One can first thin the selected pairs to a minimal cover of the same selections so each surviving pair has a private genuine maximum. The order does not assert that a partial row restoring only that component would supply all later support.

## 2. Every cut of the residual pool

Otherwise choose an inclusion-minimal nonempty feasible $A$ inside the terminal set. Fix **any** passing rows $R_i$ for $i\in A$. For every nonempty proper $P\subset A$, some $i\in P$ fails the row test there. In particular there is an $S$ live at $P$ with
$$
           d(S)=0,\qquad i\notin O(S),\qquad S\cap R_i=\varnothing.
$$
It cannot be live at $A$. Some edge of $S$ has all original tips in $A$ and at least one in $A-P$. All those tips are outside the maximum $T=S\cup O(S)$. If we draw an arc from $i$ to any such tip in $A-P$ for each cut, the resulting digraph is strongly connected: every proper nonempty set has an outgoing arc. For $P=A-\{j\}$ the point $j$ alone supplies the edge outside $P$. With disjoint original neighbourhoods it is the unique original tip. Section 3 excludes a singleton $A$.

There is simultaneous competition in the very same witness. For that cut and failing row choose $S$ as above maximizing $|O(S)|$. For any nonempty $U\subseteq I-(O(S)\cup\{i\})$, hitting all original blockers of $U$ in $S$ costs at least $|U|+1$ points. Indeed deleting $Z$ hitting them releases $U$ together with the old answers, so $|Z|\ge |U|$. At equality the smaller selection is still live at $P$, still misses $R_i$, and has zero deficit. It cannot return $i$ as well by the cap. This contradicts the maximization. Thus every projection of the blockers to one point each admits a matching even after forbidding one exterior point. Each omitted supplier has two disjoint blockers in this maximum, since a pairwise intersecting family of singletons and edges in a triangle-free link has a common point. They need not both be lost edges.

## 3. A second obstruction on the same rows

Replace each $i\in A$ by a site seeing just $R_i$, keep $G-A$ and install any triangle-free graph $F$ on $A$ whose adjacent rows are disjoint. No triangle uses a site. For live $S$ at $A$ put
$$
 P_S=\{i\in A:R_i\cap S=\varnothing\},\qquad
 X_S=P_S-O(S),\qquad D_S=A\cap O(S).
$$
The largest output selection with exterior part $S$ has size exactly
$$
                    |S|+|O(S)-A|+\alpha(F[P_S]).                 \tag{1}
$$
Indeed every unchanged root outside $A$ keeps its original blockers, since no incident edge had a tip in $A$. The sites have only bare contacts and no neighbours in $I-A$. Thus the cap test is exactly $\alpha(F[P_S])\le d(S)+|D_S|$ on every such $S$.

The order is unchanged and marks strictly decrease, so for **every** compatible $F$ some $S$ violates this test. In particular
$$
                    \alpha(F[X_S])>d(S)\ge1.                     \tag{2}
$$
The first inequality follows by discarding at most $|D_S|$ labels. At zero deficit every passing row excludes its originally blocked selections, giving $X_S=\varnothing$. Each gainer in $X_S$ is blocked by an actual link pair on $S$, since the row keeps every bare neighbour. This pair must have a tip outside $A$ by liveness. A singleton feasible opening is impossible, as is a two-root feasible opening with disjoint rows.

A useful exact accounting of the **necessary** condition (2) uses the hypergraph of all $(d(S)+1)$-subsets of $X_S$ over live selections with $|X_S|>d(S)$. No compatible triangle-free graph can put an edge in every hyperedge. Otherwise (1) proves descent. The converse for the hypergraph alone is not claimed, because the retained old answers may themselves lose sites.

## 4. How many labels must actually participate?

Assume the chosen rows pairwise disjoint. Let $h$ be the smallest deficit contributing a hyperedge, and $U$ the union of the hyperedges. This family is nonempty by the empty template. Then
$$
                       |A|\ge |U|>M(h),                           \tag{3}
$$
where $M(h)$ is the triangle-free Ramsey order at independence at most $h$. Otherwise take such a template on $U$ and isolate the remaining labels. Every hyperedge has more than $h$ points and must contain an edge, impossible. In particular $|U|\ge3$. Every two-colouring of $U$ has a monochromatic hyperedge, by taking the complete bipartite template. Under disjoint original neighbourhoods every label of $U$ thus has both a uniquely tipped edge from §2 and an edge with another tip from §3, in its own link.

For disjoint original neighbourhoods there is an additional coupling to the cut witnesses. For every contributing $S$, its ambient rank **even with the whole pool available** is
$
                      s_G(S\cup I)=C-d(S).
$
Indeed each originally blocked root that enters needs the omission of a point of $S$ in its own neighbourhood. These omissions are distinct. The lower bound uses $S\cup O(S)$. More precisely every original maximum $T$, in particular every maximum in §2, satisfies
$
             |T-(S\cup I)|\ge d(S)+|O(S)-T|.
$
This follows by counting the same omissions without crediting the absent answers. At maximum order one may force avoidance of any independent set $Z$: a new vertex seeing precisely $Z$ would otherwise raise order at unchanged cap. Taking $Z=I$ therefore gives **one** maximum for which the bound is $d(S)+|O(S)|$ simultaneously for every such $S$. This avoidance statement needs maximum order, unlike the mark arguments.

There is also a joint bound at different depths. For $r=|U|$ and any triangle-free graph $J$ of order $r$, write $u_k$ for its number of independent $k$-sets and $n_k$ for the number of distinct size-$k$ hyperedges. Uniformly permuting $J$ onto $U$ gives
$$
                     \sum_{k\ge2} n_k u_k/\binom rk\ge1.
$$
This follows by counting the expected number of independent hyperedges, always at least one. Thus a template at the inverse Ramsey scale tests all shallow levels together, using the actual participating labels only.

## 5. Genuine forcing all the way to individual spokes

We can do better than restoring a full root at each step. Start with no demanded pairs and support only from triangles of $G[W]$. At any current support set $D$, take every triangle-free $S\subseteq W$ with $E(G[S])\subseteq D$ and $d(S)=0$. For each $i\notin O(S)$ with no bare neighbour in $S$, demand a link edge in $S$ at $i$ if none listed there already hits $S$. One may thin the new demands minimally while covering these tests. Use **only** these genuine maxima, never positive deficits.

Apply [ForcedRows §2](ForcedRows.md#2-the-local-problem-at-a-tentative-active-set-d) separately in the original links. At each root keep the forced vertices marked, the simultaneous bare orientations there and all original bare neighbours. Add to $D$ the link edges induced on forced vertices. Forced sets are monotone, so exactly this support is realized. Repeat until support stops growing. If all marked spokes are forced, the resulting derivation uses only genuine maxima with earlier support. A minimally added demand has a private genuine witness at its stage. At a positive round that witness uses newly gained support, since every previous test was already covered.

Otherwise fix the resulting partial rows. Call $P$ the roots that lost at least one mark. Outside $P$ the original rows remain intact. For $S$ safe on the supported exterior, a changed root **passes** if $S$ contains no isolate of its row and no edge of its row, using the induced graph on the row. This is exactly compatibility with that root. At zero deficit no passing root is outside $O(S)$, by the demanded pairs and bare neighbours.

Now choose a minimal nonempty $A\subseteq P$ retaining this zero-deficit property when only the rows in $A$ are changed. For any subset of the changes, liveness uses the exterior edges supported by $W$, the unchanged roots or the retained pairs of the changed rows. Restoring rows only increases this support. Sections 2–4 apply with these changes:

* For each proper nonempty subset of $A$, failure of the zero-deficit property gives a live $S$ at which some switched $i$ passes but is originally blocked. Its loss at $A$ requires an edge supported by a root across the cut. The proof of strict Hall is unchanged, since passing persists on subsets. The associated $T$ is safe in $G-i$: an edge inside $S$ cannot be supported solely by the changed $i$, since $i$ passes.
* In (1) take $P_S$ to be the passing changed roots. Template edges join disjoint partial rows and remain bare. No new triangle is created by the template. The exterior already accounts for every retained tip, including unselected sites. Thus (1)–(3) still hold. Each gainer has an original blocking pair supported by another vertex, since it cannot retain both ends itself.

In particular, for a pool with pairwise disjoint original neighbourhoods, if at most two roots tip any edges having no other original tip, the residual alternative is impossible. **Every run forces all marked spokes from genuine maxima alone.** With this disjointness, for any residual obstruction the $|U|>M(h)$ participating labels must each tip both a sole-tip edge and an edge with a second tip. This conclusion needs neither deletion of the two kinds of edge nor an identification of their witnesses.

## 6. Exact separation for the bare-row construction

Fix $m\ge2$ and $h\ge1$. Give each root a separate block from [WitnessLifts §4](WitnessLifts.md#4-even-the-forced-component-can-have-only-maximum-gap-witnesses), with no bonus points. In detail use a pentagon seen by the root, one private tip with a leaf for each edge, and a private length-three path for each nonedge. Write $a=12$. Each block contributes at most $a$ even with its root. Indeed for selected pentagon points $X$ the auxiliary points contribute at most ten minus the number of nonedges in $X$. The resulting bound is $a$ and drops by one for independent $X$, as required if the root is selected. Any prescribed pentagon edge and optimal auxiliary choices with all leaves attain $a$ without the root.

At each root $j$ add a separate group of $h$ disjoint edges, both ends seeing $j$ and no other root. Between **each two endpoints from different groups** put a private length-three path. No other edges are present. Write $b$ for the number of these paths. Their edges are bare. Triangles are just the stated block triangles and those on group edges with their roots, and the graph is four-clique-free. Root neighbourhoods are pairwise disjoint.

For fixed group points selected, the new paths contribute exactly $b$ minus the number of selected cross-group pairs at optimum. Deleting one endpoint per such pair leaves points of just one group. Hence group points and paths together give at most $b+2h$, attained on one whole group. The cap is $C=ma+b+2h$. After opening all roots every group edge is bare, and the same calculation gives exterior rank $ma+b+h=C-h$.

For any nonempty proper opening choose $j$ still outside it. Take the whole group at $j$, optimal paths and a full exterior contribution from every block. At any specified opened root choose a pentagon edge missed by its proposed independent row. Such an edge exists by nonbipartiteness. The resulting exterior maximum is live, blocks all roots and misses that row. This defeats every proper opening, even with a template among its switched sites. The full pool is feasible because no exterior maximum survives.

At the full opening, for **any** choice of the rows, simultaneously choose missed pentagon edges and take one endpoint per edge in one group avoiding its row. This gives one exterior selection of size $C-h$ missing all rows, with optimal path choices. Thus the output rank is exactly $C-h+\alpha(F)$. Every template fails when $m>M(h)$, and a suitable one succeeds when $m\le M(h)$. No enumeration of depths is needed.

This is not a minimum-marked graph. Erasing the two spokes to one group edge makes that edge bare and leaves the block bound and the upper bound $b+2h$ unchanged. The unresolved question is whether the two obstructions can coexist under full extremality, where such a partial repair is impossible.

[Checks](opening_order.py) test the order, cuts, simultaneous competition, output formula and separated block calculations.
