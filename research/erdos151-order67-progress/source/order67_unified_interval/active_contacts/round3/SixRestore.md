# Restoring private contacts of a safe exterior six

Let G be a simple K₄-free graph on 67 vertices. Call an edge marked if it belongs to a triangle of G and bare otherwise. A safe set contains no triangle and no bare edge, with labels always taken in G. Assume G has no safe fourteen.

Let A be a set of 25 vertices with minimum internal degree at least eight, no internal bare edge (B = 0) and induced excess

    e = 2|E(G[A])| − 8·25 ≤ 30.

**Every safe six Y outside A has at least 12 contacts with A. At equality all 12 edges are bare and reach 12 distinct vertices in A.** The six can have different contact counts. The proof needs neither purity of the exterior nor a criticality, signing or diameter assumption. The excess here counts every internal edge because B = 0.

## Unreached vertices and private groups

Call the six members of Y labels. Write w for the number of edges from Y to A. Let Z₀ be the z vertices of A with no neighbour in Y. A vertex of A is private if it has just one neighbour in Y. Counting at least two edges for each reached vertex that is not private gives

    P = number of private vertices ≥ 2(25−z) − w.

We use Z equal to Z₀, or Z₀ enlarged by one private vertex whose contact is marked. Any triangle-free subset of Z can be joined to Y safely. In the enlarged case just one edge joins the two sides, and that edge is marked. Thus G[Z] has triangle-free cap seven, meaning that no eight vertices induce a triangle-free graph. The [cap-seven enumeration](../../pure_neighbourhoods/five/Caps.md) gives |Z| ≤ 14.

For each label we may choose a group of private vertices outside Z belonging to that label and independent in G. To restore some of these vertices, remove their labels from Y. A triangle-free set among the restored vertices and Z then joins the retained labels safely. In fact the only possible edge across the two sides is the marked contact of the vertex moved into Z. There are no internal bare edges in A.

We show below that whenever |Z| = 14, no such group contains a triple and at most three labels can supply a pair. Consequently the sum of the six group sizes is at most nine.

Suppose w ≤ 12. Then 13 ≤ z ≤ 14. At z = 14 there is no private marked contact because moving its endpoint would give 15 vertices. Thus every private vertex can be used in its own group. Two vertices with the same label and a bare contact cannot be adjacent. But P ≥ 10, a contradiction.

At z = 13 we must have w = 12 and all contacts are private. If any is marked, move one endpoint into Z. Any remaining private marked contact must have the same label and its endpoint must be adjacent to the moved vertex. Otherwise both endpoints could be moved, as their two marked contacts would create no triangle with the labels, giving 15 vertices. The remaining marked endpoints are independent since they are common neighbours of the moved vertex and its label in a K₄-free graph. Bare contacts still cause no adjacency within their groups. All eleven remaining vertices can therefore be used, contradicting the bound of nine. This proves the stated equality condition.

## The check at 14 vertices

Write F = G[Z] and let d_F denote degree in F. For a group member x, its mask is the set of neighbours of x in Z. Each mask is triangle-free by K₄-freeness. Call a triangle-free subset Q of Z open to a mask if their intersection is independent. In this case adding the mask owner to Q creates no triangle.

For a selection of groups let hᵥᵢ count members of group i adjacent to v in Z. A simultaneous restriction is

    d_F(v) + Σᵢ max(0,hᵥᵢ−1) ≤ 7.

Indeed take the neighbours of v in Z and the selected groups, then retain all six labels except those of groups contributing a neighbour. The neighbours are triangle-free, and the restoration rule gives a safe set of size six plus the left side. This charges a label just once even when several members contribute.

The [verifier](SixRestore.cpp) uses the following necessary tests.

1. A private pair at one label cannot have a triangle-free seven open to both masks. Restoring the two vertices would give 7 + 2 + 5 = 14. A vertex of degree seven in F cannot belong to both masks by the simultaneous restriction.
2. For a private triple, each of its pairs passes the preceding tests. No triangle-free six can be open to all three masks, since 6 + 3 + 5 = 14. Apply the simultaneous restriction to the triple as well.
3. Given pairs at two distinct labels, consider each triangle-free six open to all four masks. Restoring the two pairs requires a triangle since 6 + 4 + 4 = 14. It must use one vertex from each pair and a vertex of this six. A possible edge between members of different pairs requires their mask intersection to be independent by K₄-freeness. The union of all such eligible intersections must therefore meet the six. Different tests may allow different cross edges.
4. Search for four pairs from distinct labels, using the pairwise tests and the simultaneous restriction at every vertex. For a surviving selection take the sum of degrees in F plus the sizes of the eight masks. This counts internal degrees on Z and the edges to eight distinct vertices outside Z, giving a lower bound on the sum of degrees in G[A] on Z.

The search includes repeated masks and repeated pair types. It orders candidate pairs by cost and uses nondecreasing indices so each multiset remains available. At every step it keeps candidates compatible with all earlier pairs. It takes the minimum in step 4 over full selections.

There are zero surviving triples. The minimum in step 4 is **143**, whereas the degree sum on Z is at most

    8·25 + e − 8·11 = 112 + e ≤ 142.

This rules out four pairs. The bound uses the eleven other vertices' minimum degree inside A. It does not require the masks to determine the edges among their owners.

## Enumeration and replay

The finite graph input is the cap-seven search in [Caps.cpp](../../pure_neighbourhoods/five/Caps.cpp). Its separate main checks that the saturated list at order 15 is empty. SixRestore.cpp reuses the same generator through order 14 and then visits all spanning subgraphs retaining the cap.

For completeness, any K₄-free graph can be completed to a maximal K₄-free graph without increasing its triangle-free cap. Each missing edge in a maximal graph has two adjacent common neighbours. Delete a minimum-degree vertex of degree d and complete the parent. All added edges are inside its neighbourhood S because every other missing pair retains its adjacent witnesses. Each added edge creates a triangle within S, since it had an adjacent pair of witnesses involving the deleted vertex in the child. Thus in reverse, the generator tries S and deletes edges within S by branching on a triangle until S is triangle-free. Every added edge would still lie in a triangle with two original edges if left undeleted. Branches preserve the degree floor d in the child. Each position outside S in the parent needs two adjacent neighbours in S, and each position of S serving such a witness has at most 7−2 available neighbours outside S in the parent before completion. This yields the generator's necessary inequality 2(n−d) ≤ 5d for parent order n. The routine checks maximality and the cap in each child. Its isomorphism pruning requires an explicit bijection.

Starting at each of the 48 saturated classes of order 14, a newly triangle-free eight after deleting an edge must contain both endpoints. The subgraph search checks just those extensions. If an edge deletion fails, further deletions cannot repair it. Counts below include repeated visits from different saturated parents.

Run from this directory with C++17 and assertions enabled.

    g++ -std=c++17 -O3 ../../pure_neighbourhoods/five/Caps.cpp -o /tmp/order67-caps
    /tmp/order67-caps
    g++ -std=c++17 -O3 SixRestore.cpp -o /tmp/order67-six
    /tmp/order67-six

The second executable gives the following counts. Prefix length zero counts the base visits.

| Base visits | Candidate pairs | Triples | Prefixes of lengths 0, 1, 2, 3, 4 | Minimum degree sum bound |
|---:|---:|---:|---|---:|
| 215 | 11,526 | 0 | 215, 11,526, 38,715, 11,413, 318 | 143 |

The enumeration and graph argument are outside Lean.
