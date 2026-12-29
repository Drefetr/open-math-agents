# A saturated obstruction to local descent

## 1. Statement

Fix integers $k\ge1$ and $b\ge0$. For every sufficiently large integer $C$ there is a finite K₄-free graph $G$ of exact safe cap $C$ and diameter two, with these properties.

* It is noncolourable. One specified edge $xy$ is in exactly $k$ triangles. All other marked edges are in at least two. The only partial signing splitting every triangle it touches is the empty one.
* Erasing **any** marked edge and recomputing markings raises the cap. Every triangle away from $xy$ has a private witness (a bare-free $(C+1)$-set with only that triangle). For $G-xy$, **every** safe $(C+1)$-set contains **all** $k$ former triangles through $xy$.
* Any graph on the same labels with cap at most $C$ and **fewer marked edges** must erase more than $b$ original bare adjacencies. Allow arbitrary other erasures and additions, even turning retained bare edges into marked ones. The assertion does not address rearrangements at equal marked count.
* There is a triangle-free comparison of the full order and cap $C$.

Thus $k=1$ resists even bounded loss of bare adjacencies, and $k>1$ shows why an arbitrary edge deletion need not have a private witness. The construction tests necessary conditions. It is outside the first-failure order regime.

## 2. A book between rigid graphs

Take a finite edge-minimal noncolourable K₄-free graph $F$ with no isolates. One may minimize inside the noncolourable core of [31 §2][31], whose seed construction is in [DegreeThree](../../DegreeThree/Forced.md#1-a-k₄-free-device-forcing-relative-edge-colours). This is the only existence input. Even assuming a first failure supplies a seed, since a good full signing would give the comparison.

Every edge of $F$ occurs in at least two triangles. Otherwise colour after deleting the edge, assigning arbitrary signs also to newly bare edges, then choose its sign to split the at most one restored triangle. Further, any partial signing on $F$ splitting every triangle it touches is empty. For a nonempty one, delete its support, colour the remaining edges by minimality, and put the partial signing back. This colours $F$.

Start with the book on $B=\{x,y,z_1,\ldots,z_k\}$, edges $xy,xz_i,yz_i$. Attach a fresh copy of $F$ along **each** spoke $xz_i,yz_i$, identifying one edge and using disjoint interiors. Denote the resulting graph by $D$ and its order and size by $q,m$. Any triangle involving an interior lies in its copy, and so does any larger clique involving it. The book is K₄-free, and $xy$ has precisely the $k$ indicated triangles. All edges are marked. Partial signings as above restrict trivially to each copy, and $xy$ cannot be signed alone. This proves the signing assertions already on $D$.

## 3. One selector leaf for the whole book

Use the selector of [31 §2][31] with a different list of sets. List each triangle of a copy separately and list **$B$ once**. Write $r$ for the length of this list. Each list member contains a triangle. Give every $v\in D$ a marker $p_v$ joined to $v$. For each list member $Q$ add a leaf adjacent to the markers of $Q$. Place the leaves in a full binary tree. At each internal node put two adjacent points, one seeing all leaves of the left subtree, the other all leaves of the right subtree. The tree indexes these incidences only. Call the resulting graph $J$. All edges outside $D$ are bare, by the single contacts at markers into $D$, independent leaves and disjoint child lists. In particular
$$
 |J|=2q+3r-2,\qquad s=q+r-1.
$$

A safe set uses at most $q$ points from the core–marker pairs. With no leaf it gets at most $r-1$ more. With $j>0$ leaves exactly $j-1$ branching nodes see both child subtrees occupied (suppress unary nodes in the spanned tree). This allows at most $r$ points from leaves and internal pairs together. Any selected leaf forbids all markers for its list member, which cannot be fully selected since it contains a triangle. This costs at least one core–marker pair. Therefore $S(J)=s$, attained by all markers and one point per internal pair.

For each $Q$ there is a set $W_Q$ of size $s+1$ consisting of $Q$, all markers outside $Q$, its leaf and one compatible point per internal pair. Its only edges are those induced by $Q$. Deleting any copy edge exposes such a set for a copy triangle on it, as the other two edges stay marked. Deleting $xy$ exposes $W_B$ since all spokes stay marked.

Conversely to reach $s+1$ after deleting $xy$ one needs all $q$ pairs occupied and some leaf. Each selected leaf forces its entire list member. No copy triangle was lost. Thus the book leaf is compulsory and the entire book occurs. This also proves the upper bound $s+1$ after that deletion.

## 4. Guards and the price of arbitrary rewiring

Choose a finite list of ordinary maximal independent sets of $J$ covering every vertex and every nonedge as a pair. Extend each singleton and each nonedge greedily. Repeat each list entry at least $m+b+1$ times. Write $a$ for the resulting length, allowing arbitrary extra repetitions and taking $s+a\ge2r$.

Make two independent classes $U,I$ of size $a$ with all edges between them. Each point of $U$ sees exactly its listed set in $J$. There are no $I$–$J$ edges. All new edges are bare. Within $J$ every nonedge has a common neighbour in $U$, as does any $I$–$J$ pair. Within either class use the other. A missing $U$–$J$ pair has a common neighbour in $J$ by maximality of the list entry. This proves completion.

The cap is $C=s+a$ by counting in $J$ and the two classes, with equality by adjoining $I$ to a maximum in $J$. All the displayed witnesses lift by adjoining $I$. After erasing $xy$, the same count forces $s+1$ points of $J$ in any safe $(C+1)$-set, giving the asserted simultaneous defects. No outside triangle was created.

Suppose a graph $G'$ retained all but at most $b$ old bare adjacencies and had fewer than $m$ marked edges. Every missing pair within $J\cup I$ originally had at least $m+b+1$ common neighbours in $U$ by **bare** paths. Losing $b$ old bare adjacencies destroys at most $b$ paths for that pair. Inserting the pair would therefore produce more than $m$ marked edges. Consequently none was inserted.

In $W_Q\cup I$ for a copy triangle $Q$, the only possible edges of $G'$ are now those of $Q$. To keep the cap, either $Q$ survives or one of its edges is bare in $G'$. On each copy, label deleted edges $+$ and retained edges that are now bare $-$. Every touched triangle has both signs, since a bare edge cannot belong to a surviving triangle. Rigidity of $F$ leaves every copy edge present and marked. This uses $m-1$ marked edges. The edge $xy$ cannot remain, since it would be marked too. But $W_B\cup I$ now has just the marked spokes and no triangle, violating the cap. This proves the price claim.

For fixed $k$ and fixed unrepeated list length $l$, distribute the $a$ repetitions as evenly as possible among the $l$ entries. Then one can take $b=\lfloor a/l\rfloor-m-1$ when nonnegative. In the other direction, erasing all incidences of $x$ and reattaching it just to $I$ is a descent. The new row is bare. Any intrinsic safe $C$-set off $x$ stays safe in the original graph and must use $I$, since otherwise it would need all of $U$ and $s>0$ points of $J$, impossible by vertex coverage. Thus the obstruction really does depend on the number of old bare adjacencies one can sacrifice.

Finally $n=2C+r$. Take $r$ disjoint pentagons and $C-2r$ disjoint edges. This has exactly the required order and independence number. The comparison uses no signing.

[31]: https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md#2-the-core-and-the-auxiliary-graph
