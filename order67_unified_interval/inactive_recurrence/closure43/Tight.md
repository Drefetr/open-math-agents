# The equality case of the peeling bound

For every nonempty S as in Peeling.md, equality in the weighted bound

    c(S) ≥ 5n₅ + 4n₆ + 3n₇

requires n₅ ≥ 1 or n₆ ≥ 3. In particular c(S) ≥ 3|S|+2. Indeed weighted slack is even by the handshake identity.

**A further pair exclusion.** In any minimal unsatisfiable family from the peeling proof, an internal edge xy in four family triangles can have no common position a in S. To see this, at either centre the four common positions are independent. Nonbipartiteness forces two extra positions and an edge between them, since at most seven positions occur. Each common position sees exactly one extra by triangle-freeness and minimum degree two. The two extras are exterior, since putting them on the side of the opposite centre leaves just their edge uncut. The extras at opposite ends are disjoint, since a fifth common position is impossible by the same bipartiteness argument in the ambient link. The restoration argument in Peeling.md now applies with a₀ equal to **any one** common position in S. Only this position needs an already signed edge to its extra.

Suppose equality holds and take the last block removed by peeling. For each of its centres the order h of its family link must equal the actual degree Hₓ, since no new cut edge is formed at the last step. Also j=10−h. In particular there are exactly 2h−10 interior positions. The graph on these centres given by the interior spokes is connected, since otherwise the family decomposes into systems on disjoint sets of variables, contradicting minimality. A degree-five centre suffices, so assume none occurs.

The elementary check in `tight.py` gives three remaining types, after the further pair exclusion. In each description, exterior and interior refer to the last step. Every link uses only family triangles.

* At h=6 the exterior is a four-vertex path. Each of the two interior positions sees exactly the endpoints of this path.
* At h=7 one possibility has exterior vertices z,p,p′ with only p p′ adjacent. The four interior positions are independent. Each sees z and one of p,p′, with two seeing each of p,p′.
* At h=7 the other possibility has a three-vertex path as exterior. Each of the four interior positions sees one endpoint of this path and either one or two other interior positions.

Only the last type contains family triangles with all three centres interior. Each of its interior edges occurs in at least one and at most two such triangles, so if this type occurs it fills the connected block.

**All centres of the last type.** Give each centre x a sign σₓ so no interior triangle is monochromatic on vertices. This follows from Brooks' theorem since the interior graph is connected, has maximum degree four and is K₄-free. Group the four colour classes into two pairs. At x sign the exterior spokes alternately with σₓ on the endpoints. An interior edge joining equal signs must be assigned the opposite sign to satisfy its family triangle with an exterior position. A cross edge is free. Each interior triangle has two cross edges and each cross edge is used by at most two interior triangles. Hall's theorem therefore chooses a distinct cross edge in each triangle. Give it the majority vertex sign of its triangle, and assign remaining edges arbitrarily. This satisfies the full family, impossible.

**No all-interior family triangles.** For each centre sign its exterior spokes oppositely across every edge of the exterior link. The first type has two choices, the second four. For each interior edge xy there are two common exterior positions u,v in the family. The edge xy can be signed unless x and y choose the identical **opposite** pair of signs towards u,v. A fixed choice at x forbids at most one choice at y. This holds because at the second type u,v comprise z and one of p,p′, determining the whole choice at y.

Suppose at most two centres have h=6. Then a centre of degree four in the interior graph exists, since a simple graph with all degrees two needs at least three vertices. Extend its four-edge star to a spanning tree. There are at least four leaves, so some leaf x has h=7. Let y be its parent. Choose signs at x agreeing towards the two common exterior positions for xy, always possible at this type. This imposes no restriction on y. Order the remaining vertices from the leaves towards y in the tree rooted at y. Each has a number of choices equal to its interior degree. Before y each has an unassigned neighbour and hence a free choice. At y the edge to x gives the same freedom. All interior edges can now be signed, again impossible.

Thus if there is no degree-five centre there must be **at least three degree-six centres** at the final step, as claimed. The spanning-tree argument in fact gives four when a centre of degree seven occurs there.
