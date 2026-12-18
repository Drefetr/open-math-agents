# Order 67 · Removals outside a triangle-free ten-set

Assume the [44-high hypotheses](Order67Exclude44.md) with maximum degree nine in Q. Let A be any triangle-free ten-set and R its thirteen-vertex complement. **If R has at most 33 edges, R has no [removable vertex](Order67Peeling.md).** In particular this applies to a ten-set minimising the number of complementary edges.

Suppose y is removable in R. Every vertex of R has degree at least two, since the [twelve-position exclusion](Order67IndependentNine.md) applies directly if any vertex has degree at most one. Every vertex of R sees an edge in A by the [eleven-set exclusion](Order67ElevenSide.md).

Write H = R − y and m for its edge count. If H has no removable vertex then it is covered by the twelve-position lists of the [same proof](Order67IndependentNine.md). Indeed m ≤ 31, all vertices in H have degrees three through seven, and the deleted positions in each full link include an edge. Each row on H has size three through nine since the original row has at least four members. Total charge is at most 78 − 2m. Restoring y produces no new possible conflict, so the checked exclusions of the full twelve-position inputs apply unchanged.

Otherwise remove z from H, leaving J with eleven vertices and j edges. Write h for the number of edges from {y,z} to J. The minimum degree two in R gives h ≥ 2 and h + 1_{yz an edge} ≥ 3, so j ≤ 30. As both removals extend orientations, J is on the published eleven-position exception list. Project all ten rows onto J. Their total size is at most 99 − 2j − h. Every projected row has size at least two, and a row of size two must have seen both y and z. There are at most seven such rows since y meets at most seven members of A. Hence the sum of max(0, row size − 3) is at most

    99 − 2j − h − 30 + 7 ≤ 74 − 2j.

This is exactly the budget tested on the padded eleven-position inputs in the [twelve-position exclusion](Order67IndependentNine.md). Every padded survivor with j ≤ 30 contains the forbidden K₃,₃,₃. No reinsertion check is needed.
