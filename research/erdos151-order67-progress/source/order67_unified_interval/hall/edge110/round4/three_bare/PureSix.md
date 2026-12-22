# Three bare edges and a safe exterior six

Suppose the host is K₄-free with no safe fourteen. Bare labels are inherited from the host. A safe set contains neither a bare edge nor a triangle. Let A have 25 vertices, internal marked minimum degree at least eight and at most three internal bare edges. Let Y be any safe six outside A, with w edges from Y to A. A reached vertex of A has a neighbour in Y. It is private when it has just one such neighbour.

**The six has w ≥ 11. If w ≤ 12, it reaches at least eleven distinct vertices of A.** More precisely, it reaches at least ten, and at reach ten at most seven of these vertices are private. At reach ten in either nonmatching path shape, the private bound improves to six. This result allows a mixed exterior.

## The missed set

Let F consist of the unreached vertices in A. Every safe subset of F can be adjoined to Y, so F has safe cap seven. In particular each degree inside F is at most seven, since every neighbourhood is safe. The [two-bare theorem](../../../../active_contacts/round3/TwoBare.md) gives order at most fourteen if F contains fewer than three bare edges. Otherwise delete one bare endpoint before applying that theorem. Thus |F| ≤ 15.

At equality all three bare edges of A are in F. Every private contact must be bare, as moving the owner of a marked private contact into F would give sixteen positions of safe cap seven. In fact a safe set there can join Y since the only possible edge between the parts is marked. Group private contacts by their neighbour in Y, called their label. Each group is independent by bareness. To restore any selection of private vertices, drop their labels from Y. All safe selections in F together with these restored vertices can then join the five or fewer retained labels.

Write h(v) for the **marked** degree in F, and d(v) for the entire degree in F. Each of the ten vertices of A outside F sees at most one end of a bare edge ij, so h(i)+h(j) ≥ 16−10 = 6. More generally, for a choice of r of those ten vertices with masks S₁,…,Sᵣ of neighbours in F, require

    h(i) + h(j) + Σₗ |Sₗ ∩ {i,j}| + 10 − r ≥ 16.

This uses only the internal marked degree floor. The finite check applies it at r = 0, 1 and 2.

## Enumerating the possible missed sets

[PureSix.cpp](PureSix.cpp) extends the two-bare enumeration. Every missing edge of a maximal K₄-free graph has an adjacent pair of common neighbours. We use the resulting saturated enumeration from [Caps.cpp](../../../../pure_neighbourhoods/five/Caps.cpp), with its [completeness argument](../../../../pure_neighbourhoods/five/Caps.md). A star is impossible by the fourteen-vertex extension theorem there. Deleting its centre leaves fourteen without bare edges and the centre would need four bare contacts.

Choose omitted vertices meeting all bare edges. In the two-edge path plus a separate edge, omit the path centre and one end of the separate edge. In a path a–b–c–d omit b and d. These choices leave thirteen core vertices. The omitted vertices have bare mate sets X, Z of sizes two and one that are disjoint in the first case and overlap in the second. For a matching, omit one end of each of the three edges. Of the eight choices, take one maximising the number of edges within the twelve remaining core vertices. Thus the number of core neighbours of an omitted vertex other than its mate is at most the core degree of that mate, by exchanging them.

For every subset of the omitted vertices, a projection consists of those vertices and the core without their bare mates. Every safe eight lies in some projection, and a triangle-free eight in any projection is safe. Therefore each projection has triangle-free cap seven. We can work with upper graphs, since an eight that is triangle-free in an upper graph persists after deletions.

1. Complete the core to a maximal K₄-free graph P. The generator gives 736 and 1,316 possibilities at orders twelve and thirteen respectively. For a single omitted vertex, try all mate sets X of the given size and all disjoint masks S of its remaining core neighbours. Require |S| + |X| ≤ 7 and the matching exchange inequality when applicable. Every triangle-free seven in P avoiding X must meet S in an edge, since otherwise it extends by that vertex.
2. Delete all edges from X to S and within X. These edges would make a triangle containing a bare edge. Check for a newly triangle-free eight in the core through a member of X. The projection using the omitted vertex avoids X and still passes the seven test. While S contains a triangle, branch on each of its three edges for deletion, checking both projections after every deletion. In the actual graph S is triangle-free, so at least one branch retains every true edge. A newly triangle-free eight must contain both endpoints of the edge removed. Keep the resulting rows and recheck the matching inequality.
3. Intersect the core upper graphs of two rows. Keep the two prescribed marked masks, allowing an edge between their owners whenever degrees permit and no triangle containing a bare edge prevents it. The latter test forbids a shared bare mate or one mask containing a mate of the other owner. Check all four projections for a triangle-free eight. For the matching, also recheck the exchange inequalities. A preliminary rejection uses triangle-free sixes in P missing both mates. If such a six meets neither mask in an edge of its row's upper graph, adding both owners gives a triangle-free eight unless the owners may be adjacent and the six contains a common neighbour.
4. For a matching combine each triple of pairwise compatible rows having distinct mates. The loop uses increasing mate indices. Intersect the three core upper graphs, restore the masks, allow each possible edge between the three omitted positions, and recheck the exchange inequalities and projections. For each subset of omitted vertices it suffices to test eights containing exactly those omitted vertices. Skip the three-vertex subset if it already contains a triangle.
5. Branch to remove violations of the degree bound and K₄-freeness. A vertex of degree above seven must lose an incident edge. A four-clique must lose one of its six edges. The core and each core plus one added position are already K₄-free, so each four-clique to check contains two or more added positions. Only edges within the core or within the omitted part can be deleted at this stage, as the masks across the cut were prescribed exactly. Each deletion is checked for a newly allowed eight containing the deleted pair in any projection.
6. Once the degree and four-clique tests pass, consider all further deletions of marked edges preserving the cap and the r = 0 inequality. This last step allows deletions even from the prescribed masks. Its isomorphism check requires an explicit bijection preserving both marked adjacency and bare adjacency. Every descendant of an isomorphic graph is represented by an isomorphic descendant of the earlier graph. Each distinct graph is checked again directly for degree, four-cliques, bareness and the safe cap by testing all subsets.

## Restoring private contacts

The tests use the method of [SixRestore.md](../../../../active_contacts/round3/SixRestore.md). A mask is safe, as it lies in a neighbourhood. A safe subset Q of F is open to a mask when their intersection is independent. Then restoring the owner creates no triangle with Q. No edge from the owner to F is bare since all three bare edges in A are inside F.

* For a private pair of one label, no safe seven is open to both, since 7 + 2 + 5 = 14. If both see a vertex of degree seven in F, restore both with its neighbourhood and get the same contradiction. Apply the r = 1 and 2 tests above.
* For three private contacts at one label, all pairs must pass. No safe six may be open to all three, since 6 + 3 + 5 = 14.
* For pairs at two distinct labels, a safe six open to all four masks would give 6 + 4 + 4 = 14 unless a triangle occurs. It must use one owner of each pair and a member of the six. Two owners from different pairs can only be adjacent if their common neighbours in F are independent by K₄-freeness. Thus the union of the eligible intersections must meet every such six. Also at each vertex v of F require d(v) plus the number of pairs both of whose members see v to be at most seven. Otherwise restore these pairs and the neighbours of v in F. Together they lie in a neighbourhood, and each pair costs just one dropped label.

The search includes repeated masks and repeated pair types. No triple and no two pairs survive. At most one of the six labels can supply a second private contact, proving the bound seven. At reach ten the weight is at least 7 + 2·3 = 13. This proves the stated theorem.

## Replay

From this directory compile with C++17 and assertions enabled. The first two programs verify the imported inputs. The third checks the new theorem.

    g++ -O3 -std=c++17 ../../../../pure_neighbourhoods/five/Caps.cpp -o caps
    ./caps
    g++ -O3 -std=c++17 ../../../../active_contacts/round3/TwoBare.cpp -o two
    ./two
    g++ -O3 -std=c++17 PureSix.cpp -o six
    ./six

Compare the last output with [PureSix.txt](PureSix.txt).

| Bare shape | Visits before isomorphism and further deletions | Classes after deletions | Private pairs | Triples at one label | Pairs at two labels |
|---|---:|---:|---:|---:|---:|
| Matching | 51 | 7 | 12 | 0 | 0 |
| Two-edge path and edge | 8 | 24 | 0 | 0 | 0 |
| Three-edge path | 224 | 97 | 0 | 0 | 0 |
