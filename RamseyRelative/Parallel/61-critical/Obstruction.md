# All edges critical, with a prescribed number of compulsory tips

**Paper construction.** For any $k\ge2$ and $b\ge1$ there is a finite $K_4$-free noncolourable graph of exact safe cap $s$ with all the following properties.

* Erasing any one edge, bare or marked, raises the intrinsic cap. There is no nonempty partial signing splitting every triangle it touches.
* A specified edge $xy$ is in exactly $k$ triangles. Every safe $(s+1)$-set after its erasure contains all $k$ tips.
* Among $K_4$-free edits preserving the cap and erasing between one and $b$ old marked edges, the **minimum number of inserted pairs is two**, even allowing unlimited bare erasures. The upper bound erases just $xy$ and strictly reduces the marked count. Pairs are counted in the final symmetric difference.

The construction admits a full triangle-free comparison. It limits what can follow from all-edge criticality alone. In particular it refutes the step “double implies private” under these local hypotheses. The bound on **marked erasures** is essential to the stated lower-bound proof.

## 1. Why the old guards fail

In [37 §4][37] erasing a guard incidence between $U$ and $J$ leaves the two separate bounds $s$ on $J$ and $a$ on the complete bipartite guard graph. It cannot raise the cap $s+a$. Even just stripping the guards need not fix the issue. For $k>1$ erase the incidence from the book leaf to the marker of one tip. To exceed the selector cap one must still occupy every slot and select a leaf. The book minus that tip still contains a triangle and all other demands are unchanged.

Below the tips have no alternative markers. We first describe the properties needed from a core, then build it in §4.

## 2. Slots and demands

Take an all-marked $K_4$-free core with independent set $Z=\{z_1,\ldots,z_k\}$. A point off $Z$ is **colourless** if it misses $Z$, and **private to $i$** if its only neighbour in $Z$ is $z_i$. Call an edge off $Z$ barred if its ends have a common neighbour in $Z$. Use the following demands $Q$.

* Every barred pair is a demand.
* Every triangle off $Z$ containing no barred pair is a demand.

Thus $Z\cup Q$ contains a triangle but $Z\cup(Q-\{v\})$ is safe for each $v\in Q$. Two demands are compatible if they have a common $v$ for which $Z\cup((Q\cup Q')-\{v\})$ is safe. A demand is compatible with itself. The core off $Z$ will be connected, every edge there will occur in a demand, and each vertex $v$ there will be in a triangle with two colourless companions. This last triangle is a demand compatible with every demand through $v$. Indeed its two companions introduce no barred pairs, and after dropping $v$ all the remaining points off $Z$ are in its triangle-free neighbourhood. Hence the compatibility graph is connected.

Choose a finite walk of compatible consecutive demands visiting every demand. For the interval $[i,j]$ of this list make a leaf at $i=j$ and otherwise make two children indexed by $[i,j-1]$ and $[i+1,j]$, using fresh copies recursively. Put two copies of the resulting tree under a new root. At every split each leaf in either child has a compatible leaf in the other child, by equal index or a neighbouring index.

For each of the $p$ core vertices $v$ off $Z$ make a bare pentagon $v a_v b_v c_v d_v v$ using four fresh points. For each leaf add one vertex seeing $a_v,d_v$ for all $v$ in its demand. For each internal node add an adjacent pair, one seeing every leaf in the left child and the other every leaf in the right child. Add no other edges. These additional edges are bare by the disjoint leaf lists at a split, independence of the leaves and nonadjacency of $a_v,d_v$. No triangle is added.

With $r$ leaves the order and cap are
$$
 n=k+5p+3r-2,\qquad s=k+2p+r-1 .
$$
Indeed at most $k+2p$ points come from $Z$ and the pentagons. With no leaf take all of $Z$, the pairs $a_v,c_v$ and one point per internal node. With $j>0$ leaves, exactly $j-1$ nodes have selected leaves on both sides, by counting splits in the spanned binary tree. At most $r$ points come from leaves and internal nodes together. To exceed $s$ one needs all of $Z$ and two points in every pentagon. A selected leaf forces every demanded $v$, as otherwise only adjacent $b_v,c_v$ would be available. This forces a triangle. The same count gives a full comparison since $n\le3s$ and $M(s)\ge4s-4$ for $s\ge4$ by [48 §1](../48-synthesis/Bridge.md).

For each leaf use the following candidate of size $s+1$. Take that leaf, $Z$, a compatible choice of one point per internal node, and in demanded pentagons take $v$ and one of $b_v,c_v$. In every other pentagon take $a_v,c_v$ or $b_v,d_v$. Its only edges lie in $Z\cup Q$. **Any single specified vertex outside $Z\cup Q$ can be avoided**, allowing the choice of a different leaf with the same demand. For a specified leaf choose the other copy. For an internal point below the root use the other copy and choose freely in the unused subtree. For a root point choose a leaf on its own side, and for a pentagon point use the alternative filler.

Every bare deletion is critical.

* Erasing a pentagon edge allows three independent points there. With no leaf and all other core points off $Z$ omitted, the count rises by one.
* Erasing a leaf contact to $a_v$ or $d_v$ allows respectively $a_v,c_v$ or $d_v,b_v$ there in the candidate. Only $Q-\{v\}$ is forced.
* Erasing an internal pair edge allows both points with no leaf.
* Erasing a node-to-leaf contact permits that leaf and a compatible leaf in the other child. Use the freed point at their split and one point at every other node. Take $Z$ and fill the union of the demands as above except for their shared $v$, where just $b_v$ is taken. This gains two leaves at a loss of one pentagon point, and compatibility ensures safety.

## 3. Lower and upper bounds on insertions

The core below has more than $b$ vertex-disjoint spine pairs off $Z$ like $xy$, each with common neighbours exactly $Z$. The following are its other properties.

1. Each non-spine edge has more than $b$ triangle witnesses. Every spoke $z_i u$ has more than $b+2$ common neighbours private to $i$.
2. Every nonbarred edge off $Z$ has at least three colourless common neighbours.
3. Every point off $Z$ missing $z_i$ has more than $b$ common neighbours with $z_i$.

Consider erasing between one and $b$ old marked edges and inserting at most one missing pair, with arbitrary bare erasures. No $z_i z_j$ can be inserted in a $K_4$-free result. One spine with its four contacts to these tips survives, since the corresponding edge sets are disjoint across spines. Every retained non-spine core edge stays marked, since destroying one of its support triangles needs a separate erasure per witness. An inserted pair from $Z$ to the rest of the core is also marked by property 3.

Choose any erased core edge and make one of the candidates of §2.

* For an erased barred pair use that demand.
* For an erased nonbarred pair off $Z$ use its triangle with a colourless third point avoiding both possible insertion endpoints.
* For an erased spoke $z_i u$ take a common neighbour $w$ private to $i$ avoiding the insertion endpoints, and use the barred pair $uw$.

In each case the old triangles of $Z\cup Q$ are all destroyed and no intact spine is present there. If possible avoid one insertion endpoint by §2. If both endpoints belong to $Z\cup Q$, the insertion must join a tip to a point of $Q$. It stays marked and cannot close a triangle in this candidate. In the first case the pair was erased. In the second the third point stays colourless and the opposite pair was erased. In the last case only $u$ could get the new contact, to $z_j$ with $j\ne i$, and $w$ misses $z_j$. Thus the candidate is intrinsically safe even after recomputing marks. This proves the lower bound and in particular criticality of all marked edges.

On erasing just $xy$, the count of §2 forces $Z$ and some whole demand. Only the pair $xy$ can be such a demand since its only common neighbours were in $Z$. Thus every witness has all $k$ tips. Choose a private common neighbour $v$ of $x,z_1$ missing $y$ as supplied by §4. After erasing $xy$, insert $ya_v,yd_v$. Both are bare since $y$ misses $v$ and the other vertices of its pentagon, and $a_v,d_v$ are nonadjacent. There is no new triangle. Every candidate exceeding the cap would need $x,y,Z$, hence must omit $v$ because $xz_1v$ survives. It can no longer fill this pentagon. The cap is preserved and the marked count drops.

## 4. Building the core

Use a finite edge-minimal noncolourable $K_4$-free graph $F$ without isolates, as in [37 §2][37]. It is connected, every edge belongs to at least two triangles and any partial signing splitting every touched triangle is empty, since otherwise a signing of the proper remaining subgraph completes it. An independent blow-up of $F$ replaces each vertex by independent clones and each edge by all edges between its classes. Rigidity persists by restriction to one representative per class, including any specified edge. Such a blow-up remains connected after losing one point when each class has at least two members.

**A base unit.** Start with $xy$ and its $k$ triangles on $Z$. Along each of the $2k$ spokes glue a fresh uniform $(b+5)$-fold blow-up of $F$ by identifying a chosen edge with the spoke. The interiors are disjoint. Within this unit, only the spine might have multiplicity at most $b$. Each spoke from $Z$, including all new incidences there, has at least $b+5$ private supports from an interior clone class (at worst one clone is a spine endpoint, and at least two classes supply supports). Each vertex off $Z$ belongs to a nonbarred edge off $Z$. A neighbour of $z_i$ sees a colourless clone of $z_i$ in the same copy and colourless points themselves have only nonbarred incident edges. The unit minus $Z$ is connected.

**Attachments.** Along each nonbarred edge off $Z$ of a unit attach another fresh uniform blow-up of $F$, with class size $t=k(b+1)+5$. Fix the edge of $F$ used for the identification. Choose a maximal independent set $D$ of $F$ containing a common neighbour of its ends. Thus neither end belongs to $D$. Regard the clones of $D$ as slots to be identified with old vertices in other units. In each such class label $b+1$ slots for each $i$ as private to $i$ and the remaining five as colourless. The slots are independent. The new non-slot vertices are colourless.

**Identifications.** Number all slots across all attachments of one unit $1,\ldots,R$, using the identical numbering in every unit. Use four cyclic layers of $R$ units each, all sharing $Z$ and otherwise disjoint before identifications. In every unit of layer $l$ identify slot $j$ with one fixed old vertex of its specified type in unit $j$ of layer $l+1$ modulo four. Choose the same target for that slot from all sources in one layer. Such vertices exist in each base unit, using a private spoke support or a clone of a tip. These identifications are injective within each source unit. They join the off-$Z$ parts into one connected graph, since each unit reaches every unit of the next layer via connected attachments.

**Checking all triangles.** Off $Z$ a triangle within a layer lies in a base unit or in one attachment, by gluing along edges. A triangle using two layers can only have one target, since different targets from a source are in different units and hence independent. Its adjacent source pair is in a single source unit, and the target represents a unique slot there. Both contacts come from the same attachment, which already contains the edge between the two source points if present (the only old points in it are its two ends). The same reasoning puts any larger clique off $Z$ in one piece. Thus no spine acquires a new common neighbour off $Z$. A $K_4$ through a tip would require a triangle in its neighbourhood. There is none inside a base unit, and in an attachment only its two ends and the independent slots could see the tip. The two ends are nonbarred in the base and never acquire new contacts to $Z$. This rules out the clique. In particular a private support from the $xz_1$ copy still misses $y$.

Every edge except spines lies in a blow-up, verifying the required support counts. Every nonbarred edge off $Z$ belongs to an attachment, where every class has at least three colourless representatives, even allowing the two identified ends. This supplies the colourless third points and a triangle with two colourless companions at every off-$Z$ vertex. Each old vertex off $Z$ occurs as an attachment endpoint. Such endpoints and all new non-slot vertices see a whole class of slots by maximality of $D$, giving property 3 simultaneously for every missing colour. The slots themselves are old vertices in other units. Finally any partial signing is empty on each blow-up by rigidity and then on each spine by its triangles. The noncolourability and all claims follow.

[37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Obstruction.md
