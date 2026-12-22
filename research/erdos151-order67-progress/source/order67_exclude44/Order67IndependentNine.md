# Order 67 · Every nonneighbour of a nine sees an edge of its link

Assume the [44-high hypotheses](Order67Exclude44.md) and maximum degree nine in the 23-vertex critical core Q. **If v is a nine and x is nonadjacent to v, their common neighbours contain an edge.** Consequently every residual at a nine has maximum degree at most seven. This holds for all nines, independent of the extremal choice.

## A twelve-position exclusion

Let A be any triangle-free ten-set and v an outside vertex with at most one neighbour outside A. Write H for the twelve vertices remaining after removing A and v, and m for the number of edges in H. We first show that **m ≤ 34 is impossible**.

Every vertex of H has an edge in its contacts with A, since [there is no triangle-free eleven-set](Order67ElevenSide.md). Consequently its degree in H is at most seven. Its degree is at least two, since otherwise deleting v and then this vertex reduces the complement to eleven positions by two deletions at degree at most one. This is excluded by [the first round](Order67Exclude44.md) and [the eleven-position test](Order67NineLimit.md).

For clarity, the first-round argument still applies with two deleted vertices. Before an exchange restore the two in reverse order, both with at most one neighbour present. A single exchange of a position with a member of A increases each of these degrees by at most one, and moving a position into A cannot increase either. Each restoration with at most two neighbours preserves a conflict-free orientation by the [deletion rule](Order67Peeling.md). The individual row test uses no lower bound on the number of rows. Thus the same eleven-position exception and first-round tests apply. The only code passing the first round at maximum degree nine fails the eleven-position test linked above.

Each member of A has at least four neighbours outside A by the independent-set bound in its link. Its row in H therefore has size three through nine. The sum of the ten row sizes minus thirty is at most 78 − 2m by the degree bound of nine at each vertex of H. In the [orientation packing argument](Order67Finish36.md) v can be restored last with no head. Its one possible residual neighbour creates no triangle or conflict.

If H has no removable vertex, use the [same lists as for the eleven-set](Order67ElevenSide.md), now allowing maximum degree seven and edges through 34. For 28 through 34 the maximum degree is five, six or seven. All required bases are [covered by the rooted generation](Order67Layer34.md) since the omitted link positions contain the edge in A. Require the maximum edge codegree of four in this branch. Use all 46 sparse representatives at 27 before the earlier row tests. The smaller densities already admit direct orientations.

Otherwise delete a removable position z. Its degree d in H is at least two. Let J be the resulting eleven-position graph with j = m − d ≤ 32 edges. It must lie in the published 1,001 exceptions since an orientation on J extends by restoring z, then v. Each projected row M contributes max(0, |M| − 3), at most its charge before projection. Thus the charge on J is at most 78 − 2m ≤ 74 − 2j. Pad with an isolate for the search. As in the eleven-set proof this padding does not affect any conflict.

| Edges on positions tested | J, padded | H, no removal |
|---:|---:|---:|
| 25 | 1 | 0 |
| 26 | 4 | 0 |
| 27 | 21 | 46 |
| 28 | 46 | 360 |
| 29 | 51 | 2,238 |
| 30 | 78 | 11,187 |
| 31 | 98 | 41,323 |
| 32 | 111 | 106,908 |
| 33 | 0 | 193,532 |
| 34 | 0 | 253,989 |

Use targets 75 − 2j and 79 − 2m, with the separate verifier allowing all triangle-free masks through size nine. Of 609,993 inputs, 72 remain. Of these 68 contain the [forbidden tripartite graph](../order67_exclude46/Order67Exclude46.md) K₃,₃,₃. The last four are padded, with 31 or 32 edges.

Add z back to each of the four with every neighbourhood of size two through 34 − j, even allowing choices which would fail removability. There are 385 trials. Nineteen satisfy the degree interval and edge codegree cap. At each position of degree seven the internal neighbours must induce a graph obtained by deleting an edge's two endpoints from a nine-link. Test the sorted multiset of neighbour-degree lists against those of every such deletion. No trial passes. The signature comparison may admit unrelated graphs, but cannot reject an actual induced copy.

## Applying the exclusion at a nine

Fix any nine v. Let S = N(v) have t edges and s nines. Write R for the thirteen remaining vertices, e for their edge count and r for their number of eights. For x in R write Cₓ for its contact set in S, cₓ for its size and dₓ for its degree in R. Counting the edges between S and R gives

    Σ cₓ = 63 + s − 2t = 117 − r − 2e,     2e + r = 54 + 2t − s.

We first prove e ≤ 40 without assuming that every contact set contains an edge.

### A preliminary count

For a contact set containing an edge, call any contact meeting every edge a centre. Restrict attention for now to those x with an edge in Cₓ, cₓ ≤ 3 and dₓ ≥ 6. If there are two contacts, charge one unit to each endpoint. For a three-vertex path charge one unit to its middle. For an edge and an isolated contact charge half a unit to each endpoint. Each such x charges 4 − cₓ in total, all to centres.

Suppose two distinct x,y charge the same u. Deleting u from S and inserting both x and y yields ten vertices. If this set is triangle-free, the outside degree of v is one. With Mᵤ = N(u) ∩ R the other twelve positions span

    e − dₓ − dᵧ + 1[xy is an edge] + |Mᵤ| − 2.

This is at most 34. Indeed |Mᵤ| ≤ 6 by minimum edge codegree two, which suffices through e = 41. The admissible nine-links have t ≤ 16, with minimum link degree at least three when t = 16. These facts are verified from scratch in checkDirectNine.cpp. Therefore e ≤ 43. At e = 42 either t = 15 and s = 0 or t = 16, so |Mᵤ| ≤ 5. At e = 43 both t = 16 and s = 0, so |Mᵤ| ≤ 4.

The twelve-position exclusion thus forces xy to be an edge and x,y to share another contact w. Since uw would give a K₄, the common contact w must be isolated in both contact sets. Both charges are halves. At most two positions charge u because they are pairwise adjacent in its triangle-free link. The total charge is at most nine.

The only omissions with positive 4 − cₓ are eights with three contacts containing an edge, costing at most r in total, and positions with independent contacts. Let I be the latter set. Any two members of I are adjacent and share a contact, since otherwise adding them to S gives a triangle-free eleven-set. Thus |I| ≤ 3. A singleton contributes at most four and two members at most six. Three members have no common contact by K₄-freeness, so each sees at least two contacts, again costing at most six in all. It follows that

    2e + r − 65 = Σ(4 − cₓ) ≤ 9 + r + 6.

This proves e ≤ 40.

### Eliminating independent contacts

Suppose x is in I. Take A = S plus x. Initially v has no residual neighbour. The row at x has size l ≥ 4 and the twelve remaining positions H span m = e − l edges. Only m = 35 or 36 remains. Thus l ≤ 5. Every other row has size at most six since its owner sees v and at least two positions in S.

A vertex y of degree at least six in H has two or three contacts in A. They induce a triangle-free graph with an edge, so some contact u meets all those edges. Exchanging u and y keeps A triangle-free. The outside degree of v becomes at most one. The new edge count on the other twelve positions is

    m′ = m − deg_H(y) + |Mᵤ| − 1.

At m = 35 a degree of at least six exists by the degree sum. Any such exchange gives m′ ≤ 34. At m = 36 a degree seven gives the same contradiction. Otherwise H is six-regular. Every vertex now needs a centre with a row of size six, since any smaller one again gives m′ ≤ 34. The total row charge is at most six and the row at x has size exactly four. At most one row of size six is possible. It cannot cover all twelve vertices, completing the proof.

## Replay

Use Bash, GNU tools, Python 3.10+ and GCC with C++17 and assertions enabled from order67_exclude44 beside the published proof directories.

    bash replayIndependentNine.sh
    bash replayIndependentNine.sh --short

The short run checks the 72 final cases in leftIndependentNine.txt. To reuse completed generation, pass --census followed by directories containing sorted fast files for degrees five through seven at edges 28 through 34. The script deduplicates and checks a hash of the combined filtered inputs before packing. The staged verification used separate sweeps through 33 and the existing 34-edge lists, with a second run checking the packing witnesses and final tests. This is a computer-assisted argument outside Lean.
