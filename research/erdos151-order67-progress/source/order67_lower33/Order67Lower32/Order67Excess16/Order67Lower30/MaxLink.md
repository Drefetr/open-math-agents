# Contact units in completed links

This calculation applies before any reduction increasing H. Keep the original labels after the completion among existing highs used in Order67G11LowerFrontier.md. The notation here is local. For a middle vertex y, let h denote its marked degree, F an inclusion-maximal triangle-free completion on those h neighbours and k its independence number. Take R to be the **edge union** of minimal noncolourable marked graphs. Let S consist of the neighbours of y along R edges, with r=|S|. For the colourable case take R empty.

For v in the completed link put u(v)=h−1−deg_F(v). In the original contact sum, y contributes through marked incidences from v towards x only if v and x have a common neighbour within the actual link at y. The two positions must therefore be nonadjacent in F. Thus u(v) still bounds all such units, and the sum over v in a specified recipient class is bounded by its share of these u values.

## Exact enumeration

For h=2 through 13 extend each preceding representative by a new vertex with nonempty neighbourhood M. Delete exactly the old edges internal to M, retaining the result if every nonedge has a common neighbour. To see completeness, remove any vertex of the desired graph. Only nonadjacent pairs inside its former neighbourhood M can now lack a common neighbour. Extending to a maximal triangle-free graph by successive edge insertions therefore inserts edges only within M. This produces a parent from which the extension recovers the desired graph.

MaxLink.cpp checks triangle-freeness and the common-neighbour rule. For efficiency it groups graphs by the sorted collection of multisets of neighbour degrees and then discards a graph only upon finding an isomorphism. The recursive test assigns an image and restricts every remaining image set for both adjacency and nonadjacency. The counts in increasing h are 1, 1, 2, 3, 4, 6, 10, 16, 31, 61, 147 and 392. The independence number follows by counting edges on every subset.

For r=0 use the empty set. Otherwise r≥8. On S require minimum degree two, at least max(10,r) edges, and at least two within-part edges for every cut. Indeed every spoke of R belongs to some minimal obstruction, so it occurs in at least two triangles of R by the critical link condition. One such obstruction supplies the cut bound, which survives all further vertices and edges. The ten-edge minimum follows from the critical link bound in the previous work, also directly for the small orders by enumerating the cut condition on eight or nine vertices. The degree sum gives the r bound. We apply these necessary conditions to F[S], which contains the R link. This deliberately permits completions that may never occur.

## Summation

The rank bonus at y is ρ=2e(F[S])−3r. Summed over all y this is nonnegative. The R triangles already supply at least 6|E(R)| in the first term by critical column rank. The second term sums to exactly this number. This argument requires only rank inside R.

Each record stores ρ and the two sorted lists of u values on S and its complement. There are 11,232 distinct records including the empty link, with equal records for different triples (h,k,r) counted separately. For the local upper bound on all u take the maximum combined sum over the records with this triple. For the rank-adjusted bound take the maximum of that sum plus ρ, then sum the resulting inequalities over all y. Since the total bonus is nonnegative, this bounds all u as well. The same rule works for any global recipient class and any fixed nonnegative coefficient on ρ. For instance, if y has a marked neighbours in the live set, a≥r, their u sum is bounded by the sum on S plus the largest a−r values in the other list. All high recipients lie outside S, so for any integer i≥0 their u sum is at most i per incidence plus the sum of (u−i)₊ on the other list.

Run python3 -B MaxLink.py with g++ supporting C++17. The records() function returns the individual records by (h,k,r). For each triple the bounds() function supplies the maximum total, maximum on S, maximum bonus, maximum total plus bonus, and the twelve positive-part bounds for i=0 through 11. An absent triple cannot occur.
