# A small marked boundary forces a single exterior centre

Use the **reduced** marked graph. Let A support the union of the minimal noncolourable subgraphs, O be its complement, c the number of marked edges from A to O, and m the number of mixed highs. Exactly r+m outside vertices have positive marked degree, by the degree floor six. The order floor a≥24 and H≥33 give r≤10.

**Claim.** If c=0 then r+m=0. If 1≤c≤8 then c≥5, r+m=1, all crossing edges share one outside endpoint, and there are no marked OO edges. The last step at c=8 uses r≤10.

* If r≥2 then c≥9.
* If r=1 then c≥5. If r=0 this argument permits c=0.
* In the single-centre case the outside vertex has marked degree c. At c=8 it is necessarily an inactive low, since a high has marked degree at most seven.

This also applies to a reduced host with precisely 33 highs. There the 514 original-33 triples give e≤24. Every e=24 row has a≤32 and D−e≤7. That would give r≥2 and c≤7, impossible. Consequently **e≤22** there. Signing may increase H and decrease e, so this statement alone does not lower the e ceiling in the original host.

## Crossing graph

No nonempty partial signing giving both signs to every touched triangle exists by [reduction](MiddleAudit.md). The subgraph consisting of OO and crossing edges is colourable since a minimal obstruction there would have support meeting O. At c=0 this colours all OO edges and signs every triangle meeting one of them, so none exist.

Form a graph F on the c crossings. Each AAO triangle gives an X edge between its two crossing positions, each AOO triangle a Y edge. An X edge fixes the outside endpoint and a Y edge the active endpoint. A triangle of F would be three pairwise intersecting crossing edges, necessarily a star by bipartiteness of the cut. The three other endpoints would form a triangle, giving a forbidden four-clique. Every component is nonbipartite, or its crossing positions alone admit a signing by alternating signs. Thus when 0<c≤8 the graph is connected, triangle-free and contains an odd cycle of length at least five.

If all edges of F are X then all positions have the same outside centre. No triangle uses both OO and crossing edges, so colouring the OO edges alone signs them and there can be none. If all edges are Y the colouring of OO and crossing edges gives a nonempty signing. It remains to analyse mixed labellings.

## Exact check

Run `python3 -B Crossing.py` with Python 3.10 or later, assertions enabled. The check uses no outside files.

* A shortest odd cycle is induced. Start from a five-cycle or seven-cycle and add vertices in connected order with a nonempty independent earlier neighbourhood. This covers all possible F up to isomorphism. Only an explicit bijection carrying every neighbourhood to the corresponding neighbourhood can certify a duplicate.
* Assign X and Y in every way with at least one Y. The components of X give forced equalities among outside endpoints, and the components of Y do the same for active endpoints. Check that no two positions already have both endpoints equal. An X edge forces adjacency on the corresponding active pair, and similarly a Y edge on the outside pair. If this forces another edge of F then require it. Two adjacent outside endpoints sharing two adjacent active neighbours would make a four-clique. These checks use forced equalities only, so distinct names need not mean distinct vertices.
* Fix any good colouring of OO. For each named OO pair used by Y, allow an arbitrary sign, even ignoring further identifications or constraints from OO triangles. Give a crossing position sign −1, 0 (unsigned) or 1. On X require opposite values, allowing two zeros. On Y opposite nonzero signs already suffice. Two zeros cannot work, and otherwise require the opposite of the nonzero sign on the OO edge. The code lists all consistent requests from such assignments, then tests all signs on the named pairs against those requests. A successful extension signs every touched triangle in the host and is nonempty because some Y edge uses a coloured OO pair.

| c | Graphs | Labellings through elementary tests with Y | Labellings with an exception |
|---:|---:|---:|---:|
| 5 | 1 | 1 | 0 |
| 6 | 2 | 4 | 0 |
| 7 | 15 | 73 | 0 |
| 8 | 85 | 421 | 1 |

The only exception has a five-cycle of X edges and a four-cycle of Y edges sharing one crossing position. The latter cycle consists of four crossings at the same active vertex, with necessarily distinct outside endpoints. There are exactly two failed colourings of their four OO edges, both alternating. Consequently **every** good colouring of OO would have to alternate there.

## Eliminating the alternating cycle

Retain the three vertices of two adjacent edges of that cycle, together with every inactive low. This gives at most 13 vertices in O. Every four-clique-free graph of order at most ten admits a proper four-colouring by the project's [earlier finite check](../../order67_lower33/Order67Lower32/Order67Lower32.md). From 11 through 13 vertices remove an independent triple and use a fifth colour on it. Such a triple exists by the elementary nine-vertex Ramsey bound, as in [PureClipping](../active_contacts/PureClipping.md).

Properly colour the retained marked graph with five vertex colours. Label these by the vertices of a pentagon. Give its sides one sign and diagonals the other. This is a good edge colouring when pulled back to the retained graph. At the middle vertex of the chosen path, the two neighbouring vertex colours are distinct from its colour. They may coincide with one another. Permute the five labels so both are adjacent to its label on the pentagon. The two incident edges now have the same sign.

Insert the other exterior vertices one by one. Each is high, so it has at most seven marked neighbours already present. Their marked graph is triangle-free. Every two-colouring of the edges of such a link extends to the new spokes with no monochromatic triangle at the new vertex. For a bipartite component colour the spokes by its bipartition. The other components belong to the very same graph lists at orders 5–7 above. For each spoke colouring the function `spoke_check` accepts exactly the link colourings avoiding monochromatic triangles at the centre. Their union covers all 32, 192 and 4,992 link colourings across these respective lists. The check uses only the resulting set of bits and exact integer arithmetic. Components do not interact.

The inserted vertices therefore give a good colouring of OO preserving the two equal signs on the four-cycle. This contradicts forced alternation, eliminating the remaining exception. Only this last step uses the four-colouring census and r≤10.
