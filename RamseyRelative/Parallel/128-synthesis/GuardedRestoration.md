# Restoring part of a root and guarding the new support elsewhere

The control in [OpeningOrder §6](OpeningOrder.md#6-exact-separation-for-the-bare-row-construction) admits a repair by removing the two spokes to a single link edge. Here we allow arbitrary partial rows and **new bare contacts outside the old links**. With disjoint original root neighbourhoods, each elementary restoration that avoids the installed guards must expose a five-cycle at another root. Every elective guard has a private original maximum. The same rows still face the simultaneous Ramsey test, with overlaps measured after adding the guards.

## 1. The common choice

Take a graph $G$ without four-cliques, of safe rank $C$, minimizing marks at its order and cap. Safety excludes triangles and bare edges. Open independent marked roots $I$ and put $W=V(G)-I$. Use $O(S)$ for all roots originally returnable to an originally safe $S\subseteq W$, and $d(S)=C-|S|-|O(S)|$. Independence makes the returns simultaneous.

Write $B_i$ for the original bare neighbours of $i$ and $L_i$ for its link. Choose at each root

* a set $M_i\subseteq N_G(i)-B_i$ of marked contacts to retain, with no isolate in its induced graph (possibly empty),
* an independent set $Z_i\subseteq W$ containing $B_i$, disjoint and anticomplete to $M_i$ in $G[W]$.

The row is $R_i=M_i\cup Z_i$. Keep $G[W]$ fixed, keep the roots independent, and use exactly these rows. Thus the contacts to $Z_i$ are bare, and the triangles through $i$ are exactly those on edges inside $M_i$. All are original triangles. In particular no exterior edge gains a tip that it lacked in $G$.

An exterior selection $S$ is live if it contains no triangle and all its edges have a tip in $W$ or both ends in some $M_j$. Root $i$ passes if $S$ misses $Z_i$ and contains no edge inside $M_i$. Impose just the genuine-maximum condition
$$
             S\text{ live},\quad d(S)=0,\quad i\text{ passes}
                           \quad\Longrightarrow\quad i\in O(S).          \tag{1}
$$
Assume some choice satisfies (1) with at least one original marked contact lost. This includes the stalled genuine forcing run of [OpeningOrder §5](OpeningOrder.md#5-genuine-forcing-all-the-way-to-individual-spokes). Among such choices maximize $\sum_i|M_i|$, then minimize $\sum_i|Z_i-B_i|$. Take this one choice throughout. A root with full marked contacts needs only $B_i$ since passing on the original row already implies membership in $O(S)$.

At least two roots have lost marked contacts. Indeed if only one changes, any safe excess needs one more passing root than originally available, forcing $d(S)=0$ and a violation of (1). This would give mark descent. Consequently restoring even one whole changed root leaves strict mark loss.

Every $z\in Z_i-B_i$ has a private live $S$ at deficit zero with $i\notin O(S)$, no selected edge inside $M_i$ and $S\cap Z_i=\{z\}$. Otherwise delete that contact. Liveness does not change. In particular $S\cup O(S)$ is a genuine maximum. Elective guards may be old marked neighbours now kept bare, or new contacts.

## 2. An elementary restoration

At a changed root $j$, try either of the following enlargements, using original marked contacts only.

1. Add $x$ outside $M_j$ with a neighbour in $M_j$.
2. Add the ends of a link edge outside $M_j$ when both are anticomplete to $M_j$.

Call the added set $P$. The new set $M_j\cup P$ has no isolates. The newly supported exterior edges, if any, form a star: they are among the edges from $x$ to $M_j$ in the first case, or the one added pair in the second. Each was bare on the exterior before restoration. In particular it has no common neighbour in $W$.

**Restoration alternative.** Either $P$ meets the closed neighbourhood in $W$ of an elective guard of $j$, or there are a different changed root $i$, a newly supported edge $uv$, and a genuine maximum $T=S\cup O(S)$ such that

* $u,v\in S$, $i,j\notin T$, and $i$ passes on $S$ with its installed row,
* $u$ and $v$ have distinct neighbours $a,b$, respectively, in $R_i$, giving the closed walk $i,a,u,v,b,i$ in the current graph, a five-cycle for disjoint original root neighbourhoods,
* $S$ is live after the restoration and was not live before it.

The five-cycle is not asserted induced, and its two contacts at $i$ may be new. Its other three edges are original. If $a$ or $b$ is an elective guard, §1 supplies the corresponding private maximum in the same state.

**Proof.** Suppose $P$ misses all those closed neighbourhoods. Original bare neighbours cannot interfere because they are isolates in the original link. Keep all guards. At $j$ the pass test only gets stronger. On a newly live selection $j$ fails since a newly supported edge has both ends in its enlarged marked set. Thus any failure of (1) concerns a different changed root and a newly live selection.

Write the new edges as $uv$ with common centre $u$. For each other changed root $i$ consider just the newly live zero-deficit selections it passes with $i\notin O(S)$. Each contains $u$ and some such leaf $v$. If $u$ has no neighbour in $R_i$, add it as a bare guard to hit all these selections. If there are selections to hit, $u$ cannot already be in $R_i$: a marked contact has a row neighbour and an existing guard excludes $u$. Otherwise, when $u$ has a row neighbour, add all leaves with no neighbour in $R_i$ that occur in the selections to hit. They are independent as common neighbours of $j,u$ in the original four-clique-free graph. Again none is already in $R_i$.

These choices at different roots are simultaneous. Roots are independent and the added contacts are bare, so support does not change. If every selection was hit we increased the first objective while retaining strict mark loss. Thus a missed selection contains a newly supported edge with both ends having row neighbours. Those neighbours are distinct since the edge has no tip in $W$.

For five distinct vertices it suffices that the original root neighbourhoods are pairwise disjoint. Indeed $u,v\in N_G(j)$ and neither can then be in $M_i$, while passing excludes $Z_i$. In general the conclusion is the two distinct row neighbours, allowing a repeated vertex in the displayed walk. The supplier $j$ is originally blocked by $uv$, and $T$ is a genuine maximum by zero deficit. This proves the alternative.

One may choose a missed $S$ maximizing $|O(S)|$. Every nonempty group of roots outside $O(S)\cup\{i\}$ then has strict Hall expansion on its actual blockers in $S$. Removing fewer points than the group size violates the original cap. At equality the smaller selection still passes at $i$, avoids the attempted guards and has deficit zero. It cannot now return $i$, by the cap. It must still be newly live, since otherwise it violates the old (1). This contradicts the maximization. In particular $j$ has two disjoint blockers, even though all newly supported edges meet $u$. Indeed its blockers are singleton bare neighbours and edges of a triangle-free link, so a pairwise intersecting family would have a common point.

## 3. Consequences for the same installation

For every edge of $L_j$ not inside $M_j$, one can restore a missing end adjacent to $M_j$ or use the second move. Hence if there is no external obstruction of §2 at $j$, the closed neighbourhoods of its elective guards cover **every** missing link edge. In particular this applies to every original blocking pair on a live selection where $j$ passes. On that selection the pair itself avoids all its guards, so some endpoint has an actual adjacency to a privately witnessed guard.

There is also a whole-root test even if every elementary move hits an internal guard. Restore the full original row at $j$ and discard its elective guards. Some other changed root $i$ must have a family of newly live original maximum traces as above that no independent set disjoint and anticomplete to $R_i$ can hit. Otherwise install one such guard set per root, increasing the primary objective. For each trace choose **either** any newly supported edge inside it **or** any original blocking pair at $i$ inside it. Both lists are nonempty since $B_i$ is retained. Choices may vary by trace. On the union of the chosen endpoints take the graph induced in $W$ and pin points having a neighbour in $R_i$. This graph must contain an odd cycle or an odd path between pins. Otherwise choose a shore avoiding all pins in each bipartite component. It hits every chosen edge and is a legal guard set, since a row point among the endpoints is marked and therefore pinned. In fact **any two points of each trace** work in this argument. In particular every independent set disjoint and anticomplete to $R_i$ misses some trace entirely. If original root neighbourhoods are disjoint, each trace has at least four points from the two lists together. One can therefore use only the newly supported edges to force the obstruction in the link of $j$, only the original blocking pairs to force it in the link of $i$, or any mixture. The odd paths or cycles can depend on the choices.

Finally retain the common state of §1. For every triangle-free template on changed roots joining only disjoint **installed** rows, some live $S$ has more than $d(S)\ge1$ mutually template-independent passing roots outside $O(S)$. This follows exactly by counting the output selection in [OpeningOrder §3](OpeningOrder.md#3-a-second-obstruction-on-the-same-rows), since new guards are bare. When the installed rows are disjoint the participating labels still number more than $M(h)$ at the smallest dangerous deficit $h$. Original disjointness by itself does not ensure this last hypothesis after adding guards.

Thus the elementary physical test and the positive-deficit obstruction must coexist. The remaining problem is eliminating their coexistence. The construction does not assert that all needed guard sets can be made disjoint or that the five-cycles are impossible at Ramsey order.

## 4. Proper openings now work on the entire separated family

In [OpeningOrder §6](OpeningOrder.md#6-exact-separation-for-the-bare-row-construction), take **any** nonempty proper set of at most $2h$ switched roots. The old bare-row test on their own neighbourhoods failed even on a single switch. Here discard all their old contacts. Split the switched sites into two shores of size at most $h$ and add the complete bipartite graph between them. In every group of an unchanged root designate the two ends of each of its $h$ edges left and right. Each switched site sees all designated ends of its own shore, in **all** unchanged groups, and nothing else outside the sites.

Each row is independent. The paths between groups have length three, so they contribute no direct adjacency between designated ends. Opposite rows are disjoint and all newly installed contacts are bare. A selection using no site is originally safe. A selection using sites takes at most $h$ of them and excludes one end of every unchanged group edge. In switched groups those edges are bare anyway. Thus no group supplies more than $h$ points. The cross-path calculation gives at most $b+h$ from the groups and paths together: remove one point per occupied cross-group pair and all remaining points lie in one group. The blocks contribute at most $ma$ as before. Total rank is at most $ma+b+2h=C$, and the switched roots lose marks. This works also when $m>M(h)$, where the old full-opening template failed for every choice. Only the availability of new rows changed.

## 5. Local regression

Take roots $i,j$, the four triangles $ixy,pxy,juv,jst$, and a leaf at $p$. Optionally add a point $a$ seeing just $i,u$ and a point $b$ seeing just $i,v$. Start by removing $ix,iy,ju,jv$. Restoring $ju,jv$ activates $uv$. The original rank and the starting rank are seven, whereas the restoration alone gives eight. With neither pin one can use $iu$ as a new bare contact. With just $a$ one can use $iv$. With both pins the exposed maximum contains $u,v,x,y,s,t$ and the leaf. The two obstructing contacts give $i,a,u,v,b,i$. This example tests the elementary rule, without claiming optimality of the starting state. In fact an unrelated guard at $x$ works in the last case.

[Checks](guarded_restoration.py) exercise the local alternatives, private guards and the block calculations.
