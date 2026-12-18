# A strict triangle bound for cores of order 24

**Theorem.** Let Q be a simple K₄-free graph on 24 vertices, edge-minimal without a red/blue edge colouring avoiding monochromatic triangles. Suppose all degrees are between eight and ten and the edge count M is at most 108. Then the number T of triangles satisfies **T ≥ M + 1**.

This is a hand proof. It extends the matching argument of checkpoint 36Strict. It uses no ambient graph, link catalogue or restriction on the number of highs. The first three sections include the original matching and tree arguments for completeness. The new counts use all cycle reversals at a minimum and track two interior positions exposed by each change of cycle.

## 1. Assigning triangles

The real matrix with rows indexed by triangles and columns by edges, with entries one for containment and zero otherwise, has full column rank. Otherwise the signs of a nonzero kernel vector give a colouring of its support in which every triangle meeting that support has both colours. Colour the remaining proper subgraph by minimality. This contradicts the hypothesis, so T ≥ M.

Suppose T = M. A nonzero determinant term gives a bijection assigning each edge to a triangle containing it. For any such bijection, draw arcs from each edge to both other edges of its assigned triangle. This directed graph cannot have a directed even cycle. Indeed, colour the corresponding edges of Q alternately along the cycle, then repeatedly colour an uncoloured edge opposite a coloured successor until this is no longer possible. Every coloured edge has a successor of opposite colour. Every still uncoloured edge has its whole assigned triangle uncoloured. By minimality colour the remaining proper subgraph. Every triangle was assigned, so this gives a good colouring.

At each vertex x identify the spoke xy with the position y in the link induced by its neighbours. The assignment xy ↦ xyi gives a successor y → i in this link. Each position has one successor. The resulting directed graph, called the star at x here, has one directed cycle in each weak component, with trees feeding into the cycle. The cycles are odd by the previous paragraph, of length at least five since the link is triangle-free. Thus a star has one cycle or, only at a vertex of degree ten, two disjoint five-cycles.

Reverse any one star cycle by giving each of its spokes the triangle previously assigned to its predecessor on the cycle. This is again a bijection and reverses the chosen cycle. At every other star there is at most one change. Reversing at y changes the star at x exactly when yx lies on the chosen cycle, and then changes only the successor of position y at x.

## 2. Counting cycles and changes

Let b,f count vertices of degree nine and ten respectively. Choose an assignment minimising the number s of stars with two cycles. Write D for the number of **double** edges, those on a cycle at both ends, and Z for the number on a cycle at neither end. Counting cycle positions gives

    M + D − Z ≥ 5(24 + s).                                  (1)

In any one-cycle star, mark a cycle position if at least four off-cycle positions first enter the cycle there on following successors. There is at most one mark per star, and none at a vertex of degree eight. Thus at most b + f − s marks exist in the chosen assignment. These marks refer only to positions in the assignment.

For a double edge xy, let i be the third vertex of its triangle. At x let j be the cycle predecessor of y, and at y let k be the cycle predecessor of x. The triangles xyi, xyj, xyk are assigned to xy, xj, yk respectively, so i,j,k are distinct. Reversing the cycle at y through x changes y → i to y → k at x.

Remove position y from the star at x, keeping the remaining assignment arcs as undirected edges. The main tree is the component containing the cycle path from i to j. Other components are trees previously feeding into position y without going through any other cycle position, or an intact second cycle. If k lies outside the main tree, one of the following occurs.

* If k lies on the second cycle, the reversal at y reduces the cycle count at x by one. Call this a drop.
* Otherwise the path from k first enters the original cycle at y. The reversal makes a new cycle there. Call this a switch at x. The original cycle and the new one share only y. Both have odd length at least five. Their union has at most ten positions, so both have length five. In the original assignment the directed path has the form k → p → r → t → y. Thus position y at x is marked. After the switch it is again marked, because the other four positions of the original cycle now feed into y.

## 3. Every double edge permits a switch or a drop

Suppose neither change occurs in either direction at xy. Then both main trees contain i,j,k. Release the three named triangles and the triangles corresponding to the tree edges of the two main trees. These two sets of tree triangles are disjoint, since the ones at x avoid y and conversely.

Assign one named triangle to xy, a second to its spoke at x and the third to its spoke at y, in any order. In each main tree orient its edges towards the position receiving a named triangle and assign every other position's spoke the triangle of its outgoing tree edge. This gives a bijection. Indeed the released spokes were exactly xy and all the spokes at positions of the two trees, as the only successor leaving either tree was its cycle predecessor pointing to the removed position.

Of i,j,k two have the same parity in the bipartition of the main tree at x. Choose these two for xy and the named spoke at x. The new cycle at x has length two plus their tree distance, which is even. This contradiction proves the claim. In particular, **in any assignment**, every double has a marked position at an end or a two-cycle star at an end.

## 4. Counting all drops

Let J count doubles permitting a switch in at least one direction. Every other double permits a drop. If s = 0 then J = D. In general

    D − J ≤ f − s.                                          (2)

To see this, consider **each** single cycle reversal from the chosen minimum separately. For each reversal, the number of stars losing a cycle is at most the number gaining one, by minimality of s. Every double counted by D − J causes a loss in at least one of these reversals. For a fixed reversal at y, distinct drops have distinct losing stars x, since the changed spoke at x is necessarily xy.

An initially one-cycle star gaining a cycle must be a ten. After the change it consists of two five-cycles, one of them untouched. In the original star the remaining five positions formed a directed path of five vertices with the last vertex pointing into the untouched cycle. In fact undoing the change breaks exactly the new cycle and its last vertex must then point into the other cycle to avoid two cycles. The original star determines that last vertex uniquely. It is the only position whose successor could change to produce a gain. Hence it determines the initiating vertex y uniquely, and only one cycle at y contains the affected spoke. Across all the reversals this star can gain at most once. Summing over the f − s eligible stars proves (2).

## 5. Counting the interior positions of switches

For each of the J doubles choose one switch, say at x by reversal at y. Charge the mark at position y of the x-star. These J marks are distinct. For each of the D − J other doubles choose a drop and charge its position y at the losing two-cycle star x. These D − J positions are distinct among the 10s positions of two-cycle stars.

For each chosen switch use the two directed incidences (x,p) and (x,r) from the path in Section 2. The resulting 2J incidences are distinct, since the unique mark at x can serve only one double. Let u be p or r. The position u is off the original cycle at x. Thus at most 2Z incidences have xu also off-cycle at u.

For any other incidence, consider the assignment after just the chosen reversal at y. In the link at x, p shares neighbour k with y and r shares neighbour t with y. By triangle-freeness, u misses y, so the star at u does not change at all. Since u is on the new cycle at x, xu is now double. At x, position y is still the unique mark and the star has one cycle. Section 3 applied to xu therefore forces either a mark at position x of the u-star or a two-cycle star at u.

Charge that mark or two-cycle position at u in the **original** assignment. It was available then because the u-star was unchanged. It cannot be among the earlier charges, since xu was originally off-cycle at x and the earlier charges were all for doubles. Different directed incidences give different charged positions. Consequently

    J + (D − J) + (2J − 2Z) ≤ (b + f − s) + 10s,
    2J + D − 2Z ≤ b + f + 9s.                              (3)

## 6. Contradiction

The degree sum gives b + 2f = 2M − 192 and f ≤ 12. If s = 0 then J = D, and (1) and (3) give

    3(120 − M) + Z ≤ b + f = 2M − 192 − f.

This would require 552 − 5M + Z + f ≤ 0, whereas 552 − 5M ≥ 12.

If s ≥ 1, use (2) in (3), then apply (1). This gives

    3D − 2(f − s) − 2Z ≤ b + f + 9s,
    552 − 5M + 8s + Z ≤ f.

The left side is at least 20 and the right side at most 12. Both cases are impossible. This proves T ≥ M + 1.

For the transferred order-24 cases the resulting floors on the sum of the link edge counts, which is 3T, are 318, 321, 324 and 327 at M = 105, 106, 107 and 108 respectively. An upper bound below the corresponding floor would exclude that population.
