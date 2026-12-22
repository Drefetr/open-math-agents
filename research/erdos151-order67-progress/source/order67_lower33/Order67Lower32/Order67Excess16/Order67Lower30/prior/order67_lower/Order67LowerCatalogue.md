# The order-39 catalogue check

The argument at order 39 in [the floor proof](Order67LowerFloors.md) shows that any triangle-free graph with independence number at most ten and 117 edges on 39 vertices must be 6-regular. Deleting any closed neighbourhood leaves 32 vertices with 81 edges, maximum degree at most six and independence number at most nine.

Table 15 of [Goedgebeur and Radziszowski, Electronic Journal of Combinatorics 20 (2013), #P30](https://doi.org/10.37236/2824) gives exactly 6,592 isomorphism classes of triangle-free graphs on 32 vertices with 81 edges and independence number at most nine. The [House of Graphs catalogue](https://houseofgraphs.org/data/ramsey/minramsey/Ramseygraphs_3_10_32_e81.g6.gz) supplies these representatives. The replay verifies each member and proves that the 6,592 representatives are pairwise nonisomorphic by invariant colour refinement, additionally rooting at each vertex in the few unresolved groups. Equal isomorphism types would have equal invariant signatures in both checks. This independently checks the representatives. Their completeness uses the published count.

Of these, exactly 3,092 have maximum degree at most six. In that subset each has minimum degree at least four. If \(x,y\) are nonadjacent in the 39-vertex graph, deleting the closed neighbourhood at \(x\) leaves \(y\) with degree at least four, so they have at most two common neighbours. Adjacent vertices have none. Yet each of the 3,092 residual graphs already has a pair with at least three common neighbours. There are 754 graphs with maximum codegree three and 2,338 with maximum codegree four.

This contradiction gives \(T_{10}(39)\ge118\). Including this result in the scalar propagation raises \(T_{12}(57)\) from 247 to 248. It strengthens the residual degree penalties. The independence-cap-13 edge floors at orders 57–67 agree with the elementary version.

Run `python3 -B Order67LowerCatalogue.py` with the catalogue beside the script, or pass the archive path as its sole argument. Its SHA-256 is `17973f8fa745158a5fa8fdfd0b8d66a0a6961bbab5bf8ed4c747b32b072bfaeb`. The main overlap checker runs this catalogue check automatically.
