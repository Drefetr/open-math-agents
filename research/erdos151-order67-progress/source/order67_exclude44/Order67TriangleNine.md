# Order 67 · Two light corners of a triangle

Assume [the 23-vertex reduction](Order67Exclude44.md) with maximum degree nine in the critical core Q. A light vertex has degree eight. Let v be any nine, t its number of link edges and s its number of neighbouring nines. We prove the following necessary lower bounds on s.

| t | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---:|---:|---:|---:|---:|---:|---:|
| s at least | 1 | 2 | 1 | 2 | 1 | 3 | 5 |

In particular t − s ≤ 13. Choose v maximising e = 20 + b/2 + t − s, where b is the number of nines. The previous 181 numerical rows in domainContact35.csv drop to **130** in domainTriangleNine.csv. This gives **35 ≤ e ≤ 40**. When b = 8 the only row now has s = 1, t = 14 and e = 37. The ten-pivot tables are unchanged.

## Projecting the spokes at three corners

Consider a triangle vxy with x and y light. The root v can have degree eight or nine in this test. Let A, B, C be the common neighbours outside the triangle for edges vx, xy, vy respectively. These sets are pairwise disjoint by K₄-freeness. By the [endpoint bounds](../order67_exchange45/Order67Exclude45.md) their sizes a, b′, c are in 1 through 3, with b′ at most 2.

Delete the edge xy and take a good colouring by minimality. Freeze just the colours of edges outside the three corners. At each corner separately, consider all assignments to its spokes going outside the triangle which avoid monochromatic triangles containing just that corner. Each family is nonempty, witnessed by the colouring after deletion. Project each family to the spokes to the two common groups at that corner, in the orders AC, AB and BC at v, x and y respectively.

For any triple of projected strings, each triangle edge can receive any colour except one shared by its two spokes to some common neighbour. The three edges admit a nonmonochromatic choice exactly when all three lists are nonempty and their union has both colours. Indeed, if arbitrary choices all agree, change one edge with an alternative. Such a choice would extend the frozen colouring to all of Q. Lift each string independently to valid spokes at that corner. The three types of triangles with one, two and three corners are covered by the spoke test, the lists and the final choice.

Consequently the actual three families have **no** successful triple. The following relaxation is necessary.

* For each rooted link with the two other corners distinguished, delete their positions. Try every colouring of all remaining link edges. For each colouring form one projected family, discarding empty families. Retain only inclusion-minimal families. Replacing a nonempty family by a nonempty subset cannot introduce a successful triple.
* Retain the fixed link and distinguished positions at v. At x and y use all seven light links with every ordered adjacent pair of the required degrees. Try all identifications within each common group. The three label orders can be fixed first at v and then on B at x, since all permutations are included at both light corners.
* For each pair of families at v and x, record the set of strings at y with no successful completion in that pair. A family at y must be contained in that set for some pair and some b′. If none exists, x and y cannot both be light.

Mark positions of each allowed eight- or nine-link of maximum degree four by their degrees. Impose the forced positions from endpoint44.txt at nines, the degree-four and light-diamond restrictions at eights and the preceding pair test on every link edge with two light positions. The minima in the table follow. This eliminates 48 numerical profiles.

## Summing over the neighbours of the maximising nine

For every surviving marked link of order d, record its link size u and number h of marked neighbours. At each marked position also record its degree p and number j of marked neighbours inside that link.

For the chosen pivot use each marked link matching its t and s. Its residual contains r₈ = 23 − b − (9 − s) eights and r₉ = b − 1 − s nines. At a position x in the pivot link, the reverse marked position v in the link at x must have the same p and j, because these count all common neighbours and the nines among them. A compatible record must have

    0 ≤ h − j − 1 ≤ r₉,    0 ≤ d − h − p + j ≤ r₈.

These count neighbours of x in the residual. At a residual vertex omit the reverse position constraint and count the available vertices of each degree, excluding itself and v. For every nine require u − h ≤ t − s by maximality. Use integer addition to combine these records for the other 22 vertices, retaining the largest sum of u at each equal sum of h. The target sum of h is 9b − s by counting incidences with nines.

Including the pivot's t, the [triangle rank bound](Order67Exclude44.md) requires at least 3(92 + b/2). Three further rows fail, all at t = 10 and e = 35.

| b | s | Upper bound | Required |
|---:|---:|---:|---:|
| 12 | 1 | 292 | 294 |
| 14 | 2 | 296 | 297 |
| 16 | 3 | 296 | 300 |

The surviving counts for e = 35 through 40 are 23, 36, 30, 22, 13 and 6. No row asserts existence of a graph.

## Replay

Run from order67_exclude44 using the prior link catalogue and endpoint table, with Python assertions enabled.

    python3 -B triangleNine.py | cmp domainTriangleNine.csv -
    python3 -B checkTriangleNine.py

The second command reverses the spoke calculation by filtering base colourings at each fixed spoke string for 836 rooted corners, and explicitly enumerates the edge colours for all string triples. It checks the local primitives. It does not independently regenerate the prior catalogues. These are computer-assisted arguments outside Lean. The general maximum-nine branch remains open.
