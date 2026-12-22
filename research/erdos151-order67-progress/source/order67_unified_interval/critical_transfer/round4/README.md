# Order 25 requires at least 109 critical edges

In the historical order-67 host with 33–43 highs, let Q be a single edge-minimal obstruction to a red/blue edge colouring with no monochromatic triangle, on 25 nonisolated vertices. Then **Q has at least 109 edges**. With 42 highs in the reduced branch it has 109 or 110. The 110-edge case remains open.

The comparison point is `124095dc99a4bf61074b1d602e31d0ffe993d799`. [Round three](../round3/README.md) gives the range 108–111 for an embedded 25-vertex witness, including the lower-order imports. This round tests 108–110. The result at 108 holds throughout that host interval, independent of uniqueness or the size of the critical union. The 111-edge witness layer outside the reduced endpoint is unchanged. All degree counts and link labels here are in Q until the [transfer](Transfer.md).

| M | Excess of Q | Round-three open | Removed by integer prices | Additional sparse-complement exclusions | Left |
|---:|---:|---:|---:|---:|---:|
| 108 | 16 | 9 | 9 | 0 | 0 |
| 109 | 18 | 44 | 34 | 1 | 9 |
| 110 | 20 | 86 | 49 | 9 | 28 |

The population ID is the full tuple (M, E_Q, d8, d9, d10, d11, d12), with di counting vertices of degree i. [Prices.csv](Prices.csv) covers all 139 input IDs in [the old order](../round3/Survivors.csv). “keep” there means the price step made no deletion. Of those rows, remove every one with d8 ≥ 13 by [Sparse](Sparse.md). This gives [Survivors.csv](Survivors.csv). A surviving row is a necessary possibility only.

## The short proof at 108

1. Use the [degree and neighbour caps](../round3/Local.md) and [strict triangle rank](Rank.md). Degrees lie in 8–12. Call eights light, degrees at least nine heavy, and degrees at least ten large. For an edge, p counts common neighbours, j counts the heavy ones, and k counts the large ones. Use these three numbers in that order. A good colouring after deleting a root gives a blocked link word. The [light-pair recolouring filter](../../simultaneous_selection/transition/No14.md) preserves all actual words. Thus the prescribed paths of [Seeds.py](../round3/Seeds.py) really fail after deleting the root.
2. The new [path bound](Path20.md) leaves **no** further omission at 108 and at most one at 109 or 110. The proof identifies the two path variables in the triangle matrix of a minimal failure, applies the local prices just to its unrestricted vertices and charges the path boundary separately. All uses of the light-star arguments leave the path colours fixed. The rank needed for Q itself is T ≥ M+1, in particular T ≥ 111 at 110.
3. Run the small-link test below. At 108, give each eight or nine seven units for each large neighbour. On an eight-nine edge add the following price at the eight and subtract it at the nine.

| pjk | 220 | 221 | 222 | 320 | 321 | 322 | 330 | 331 | 332 | 333 | 440 | 441 | 442 | 443 | 444 |
|:---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Price | 5 | 6 | 5 | 6 | 8 | 8 | 5 | 7 | 7 | 8 | 5 | 5 | 4 | 4 | 4 |

At fixed population take the minimum for each small degree over rows fitting the counts of nines and large vertices, reserving a nine when it is the root. Multiply by the two class sizes and add. The prices cancel on every actual eight-nine edge, so the sum cannot exceed seven times the degree sum of the large vertices. [Floor.py](Floor.py) checks all local minima and [Floor.csv](Floor.csv) gives the nine strict contradictions. The smallest gap is 72 against 70 at (10,14,1,0,0). This certificate needs neither the large-link enumeration nor an exterior histogram.

## Replaying the small links

[Links.cpp](Links.cpp) imports the parser, components and reverse matching of [AuditCascade.cpp](../round3/AuditCascade.cpp). It starts from the same 6,591 seeds. The three classes of neighbours are marked 0, 1, 2 in ascending order. Try every large subset of the heavy positions containing the required positions. Require the sum of these class labels to be at most 22 minus the root degree. With S the link and U the vertices outside the closed neighbourhood, subtract this sum and the root excess from E_Q to upper-bound the available excess W in U.

For a prescribed path in S, remove the light positions outside the path. Close the omissions through adjacent nines outside the path, since such a nine would have lost the root and one more neighbour. A nine outside the path must also be omitted if its own link after losing the root admits a cut leaving at most one uncut edge. As in [Cascade](../round3/Cascade.md) test this last implication conditionally for each neighbour. For a nonempty omitted set only a singleton can pass, and only at 109 or 110. Then all U positions remain. For the omitted x require d(x)−1−p ≤ W since all those losses in U consume excess. Its reverse need must be zero.

At an incident small pair require the same p,j,k in both directions, exchange the endpoint degrees and cut bits and apply both reverse omission caps to one pair of offers. The reverse need counts forced eights and then nines among neighbours of the other endpoint outside the first closed neighbourhood. Repeat to stability. A required neighbour in an actual graph always supplies its row. At an eight also apply the singleton test of [LightStar](LightStar.md) to every heavy neighbour of degree D. Its reverse need computed in the eight-link must be at most 13−D. Use D = 10 as a lower bound on a large neighbour here. The singleton argument works for D = 9 as well, with a triangle-free prescribed set of order eight and at most four omissions in U. The independent [LightStar.py](LightStar.py) analysis keeps the older path cap and checks additional mixed-edge restrictions with the exact large degrees.

| M | Local markings | After reverse tests | Distinct incidence multisets |
|---:|---:|---:|---:|
| 108 | 58,808 | 56,141 | 16,081 |
| 109 | 72,192 | 67,044 | 20,351 |
| 110 | 76,468 | 70,582 | 21,570 |

Each small incidence is encoded by 1000 times the neighbour class plus 100p+10j+k. The raw file retains the zero-based seed index and large mask for orientation tests. Reverse matching precedes population pricing. Independent choices of reverse rows at distinct edges are a relaxation.

## Joint prices for all three layers

For a large root enumerate all its unlabelled triangle-free links of minimum degree two passing the cut test. Use the same [maximal-graph generation](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/MaxLink.md) and deletion recursion as TenLinks.cpp, extending the last order to twelve. Missing the degree or cut requirement persists on deletion. The numbers for 10, 11, 12 are 882, 14,002, 278,316. [Large.cpp](Large.cpp) tries all heavy markings. A light position has p ≤ 4. The small reverse rows limit 10p+j at light positions to {21,22,30,31,32,33,43,44}. A position with p > 5 or p = 5 and j < 4 must be large since no nine offers it. [Verify.py](Verify.py) checks both statements on the small rows independently at each M.

Write q for the count of heavy neighbours and k' for the count of large neighbours. With the required large positions as a lower bound, try every k' ≤ q satisfying the root's neighbour cap. Keep the maximum possible link size t for identical features, allowing different large assignments at different tests. Impose the available numbers in each class, reserving the root. Also require the neighbour excess cap with the k' cheapest available large degrees. These steps enlarge the feasible set.

Each price certificate begins with five vertex prices by degree, followed by a nonnegative rate r for link edges. Remaining entries are label and price separated by a colon. Unlisted prices vanish. Pay the lower class and deduct from the higher, using the following labels.

| Pair | Label |
|---|---|
| 8 and 9 | 100p+10j+k |
| 8 and large | 1000+10p+j |
| 9 and large | 2000 |

For every allowed row the vertex price plus rt and its signed incidence prices is at most zero. On summing, each incidence cancels and Σt = 3T. The class prices times their populations plus 3r(M+1) are strictly positive. [Verify.py](Verify.py) checks every inequality with integers. Floating-point optimisation was used only to discover prices. The complementary [sparse graph argument](Sparse.md) uses the absence of triangles on three lights in Q and a checked orientation enumeration. It also implies that at d8 = 12 the light vertices span at least 120−M edges.

## One graph versus consistent counts

[Uniform.py](Uniform.py) closes the subcase of the smallest d8 population at 110, (5,20,0,0,0), in which each degree has a single incidence multiset. Different roots may use different seeds with that same multiset. Balance eight-nine labels and impose even multiplicities at like ends, integrality of the triangle count and T ≥ 111. Exactly four pairs of multisets survive. Each has eight-link seed 232, two light neighbours per nine, all mixed codegrees three and T = 120.

For every directed spoke in a candidate pair the checker tries an opposite row and a single bijection of all common positions respecting classes and the two further labels at each third corner. Delete the edge and freeze a good colouring outside the two endpoints. At either end the possible spoke strings on the common positions form a nonempty family. Enumerate outside link colourings and project all legal spoke strings. For any two strings from opposite families the shared coordinates must contain an agreement in **each** colour, or one could restore the deleted edge. The same identification must work for the whole product of the families. Inclusion-minimal nonempty families suffice. These tests still allow separate choices at different edges.

There is also a short integer obstruction. Use 10p+j to label nine-nine edges. Among triangles of nines, every corner involving label 42 pairs it with 33. Thus every triangle containing 42 gives two (33,42) corners and one (33,33) corner. [Uniform.csv](Uniform.csv) compares the minimum of the first count per nine to twice the maximum of the second. Three groups fail. The last group, seed 1380, passes both these counts and all the local two-ended tests.

This last pair is a concrete failure of the relaxation. Five copies of 232 and twenty of 1380 give 40 mixed edges, 40 edges labelled 33 and 30 labelled 42. Every edge of the link of a light x joins nines with two common light neighbours, since 33 has none. Each nine sees exactly two lights. Consequently the second light is constant along that connected link. It has the same eight neighbours as x. Copying its spoke colours on restoring x contradicts minimality. This proves that a real witness at this population requires more than one incidence multiset in some degree class. The population itself is retained.

[Joint.py](Joint.py) separately tests all 37 residual IDs in one labelled SAT formulation. It uses one graph on 25 indices and one triangle indicator equivalent to the conjunction of its three edges for each triple. The two orientations of every potential edge therefore have the very same third vertices and endpoint degrees. Each present edge has a good deletion colouring on that graph and in that colouring must see both a red-red and a blue-blue pair of spokes on its common vertices. A full solution would still require testing Q itself for noncolourability. A model is checked separately for that property. The formulation uses selected necessary link restrictions, with no assumption that arbitrary independent seed assignments can be glued. The bounded run in [Joint.csv](Joint.csv) timed out by conflict budget on every residual ID. It contributes **zero deletions**.

## Transfer and replay

At reduced H = 42 all witnesses span A. Use [the 111-edge exclusion](../../hall/edge111/Order67Hall111.md) before identifying M = 110 with E_Q = E = e = 20. At E = 18 the witness has 109 edges and the e = 20 induced marked graph has one extra edge. At E = 20, [Union.csv](Union.csv) still allows a proper union at 22 of the 28 populations. Ruling out two spanning 109-edge witnesses with different singleton omissions from the same 110-edge graph would force the union to be minimal. See [Transfer](Transfer.md) for the proof, the bare and ambient degree constraints and the strict triangle count required of a proper union.

Apply the new floor to [the 588-row comparison fibre](../../hall/edge110/Survivors.csv) only. At E = 16 every witness would have exactly 108 edges, impossible. [Masks.csv](Masks.csv) records the eight original key fields and both masks. This removes the 196 rows at E = 16, leaving **392 rows, 10,746 histogram/X pairs and 52 (E,D) states**, down from 588, 16,119 and 78. The other two E classes are untested at the histogram level. The implication uses neither X nor an omitted histogram variable. Intersect by full key and mask with any later results. No removals are attributed to the rest of the induced layers here.

Run from `order67_unified_interval` with Python 3.11+, Bash, GCC with C++17, GNU coreutils and assertions enabled.

```sh
python3 hall/edge111/Verify.py
python3 -B hall/edge110/Check110.py .
bash critical_transfer/round3/replay.sh
bash critical_transfer/round4/replay.sh --floor
bash critical_transfer/round4/replay.sh
```

The full replay includes the floor, both exact pricing checks, the uniform case, the sparse enumeration and the union and mask files. For the optional search with python-sat 1.9.dev27 use `python3 -B critical_transfer/round4/Joint.py 1000`. It is exploratory and excluded from the proof replay.

No new Lean theorem is claimed. The [rank and light-star note](Rank.md) identifies the imports. Earlier Lean work covers parts of the local theory, including the degree-eight and diamond restorations cited by [Path19](../round3/Path19.md). The prescription transfer, graph enumerations, host reductions, degree and contact inputs, and the new population and histogram deductions remain mathematical and computer-assisted dependencies outside Lean.
