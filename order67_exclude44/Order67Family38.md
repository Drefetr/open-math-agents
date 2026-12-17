# Order 67 · The 38-edge family at a ten

Assume the 44-high case and the reductions through [pivot propagation](Order67Transfer.md). In the 23-vertex minimal core Q suppose there is a ten. Give each vertex weight equal to its degree minus eight. At a ten v write S for its neighbourhood, R for the remaining twelve vertices after deleting v and S, and s for the weight of S. Write t and e for the respective induced edge counts. B is the weight of Q.

**The ten that maximises s, breaking ties by minimum e, has 28 ≤ e ≤ 37.** This removes all 73 of its 38-edge profiles in syncDomain.csv. It also excludes 38 at a minimum-e ten, since otherwise every ten would have e = 38 by the previous upper bound. This computer-assisted argument leaves the 44-high case open.

## A bound that applies at other densities

Let x be a ten in R, with neighbourhood weight sₓ in Q and internal degree d in R. Put Y equal to its nonneighbours in R other than x. Since e = 12 + B/2 + t − s, the total weight W of R is 2e − 26 − 2t + s. The weight on Y is at least W − 2 − sₓ. Each member weighs at most two, so

    2(11 − d) ≥ 2e − 28 − 2t + s − sₓ,
    d ≤ 25 + t − e + floor((sₓ − s)/2).

At e = 38, if every ten in R satisfies sₓ ≤ s+1, then d ≤ 7 since t ≤ 20. Every vertex of R sees an edge in S, so eights and nines also have d ≤ 7. The degree sum 76 forces maximum seven and at least four positions of degree seven. A ten at such a position requires t = 20. With the sharper bound sₓ ≤ s, equality forces sₓ = s and all four members of Y to be tens. For the chosen pivot this also forces tₓ = 20 by the tie rule.

## Exhaustive generation

Take a vertex of degree seven in R. From every admissible full link of order eight through ten with maximum degree at most five, delete the contacts in S, requiring that they contain an edge. The remaining seven positions must span at least 38 − 7 − 4·7 = 3 edges. Canonicalising these bases gives 102 possibilities. The 39-edge threshold in the earlier generator would be too restrictive.

Attach four vertices with masks on the seven positions sorted by decreasing size and then decreasing mask. Try the possible edges to earlier attached vertices. This ordering can always be achieved by relabelling the four vertices. Impose K₄-freeness and degree at most seven. With n vertices yet to attach, i = 11 − n and next mask size k, the number of additional edges is at most both 7n and nk + n(i − 7) + n(n − 1)/2. Keep exactly 38 at completion. The direct screen and the relabelling of complete adjacency masks are as in [the census](Order67Census.md).

| Stage | Count |
|---|---:|
| Completed labellings | 3,481,750 |
| After removability and codegree | 2,987,221 |
| After direct orientation | 1,236,685 |
| Distinct representatives | 96,239 |
| After residual link signatures | 96,239 |
| After lower bounds on neighbouring weight | 96,191 |
| Compatible with at least one of the 73 profiles | 44,911 |
| After local exchanges and pivot propagation | 2,456 |
| After simultaneous weights and joint exchanges | 0 |

## Weight and contact tests

Use the existing necessary induced link signatures. Additionally store the maximum full ten-link edge count at each signature. A signature collision can only enlarge this upper bound. If the current internal neighbouring weight of a ten already reaches s, all its remaining neighbours must have weight zero. Its link must then have at least t edges by the tie rule. The partial assignment uses the least available weights at unassigned positions. Reject internal edges with five common neighbours unless one endpoint is a ten, and those with four unless one endpoint is at least a nine. These are the previous two-endpoint tests on links of orders at most nine and at most eight respectively.

A nine of residual degree seven has exactly two contacts in S, necessarily adjacent. Every edge from it in R has an internal common neighbour. Otherwise both contacts would have to be common neighbours by minimum link degree two, giving a K₄.

For u in S put Mᵤ = N(u) ∩ R. The total of |Mᵤ| − 3 is P = 40 + s − 2t. Each term is nonnegative by the earlier row bound. Let r count the degree-seven positions i for which R−i misses the eleven-vertex exception signatures. With z tens in R we require

    max(r, 2r − z) ≤ 4P.

Indeed each such i has two or three contacts. In the two-contact case both are exchange centres and in the three-contact case at least one is. A centre row through i must have at least four members, since otherwise the exchanged vertex is removable and the orientation of R−i extends. A row of size m ≥ 4 can serve at most m ≤ 4(m−3) obligations. At most z of the r positions can have three contacts. Summing proves the bound.

Apply the local and joint tests of [the transfer proof](Order67Transfer.md) with these restrictions. The initial charge cap is the largest among compatible profiles. A direct orientation is accepted only after checking it. Exhausting a search budget retains the possibility under test. All 32 shards use 4,000 nodes for the exchange orientation screen. No timeout is counted as an exclusion.

## Verification

Run from order67_exclude44 with the earlier catalogues and sibling proof directories in place, using GCC C++17 with assertions, Python 3.10+, Bash and GNU utilities.

    bash replay38.sh

The script rebuilds the graphs from the links, checks the empty output and compares the intermediate SHA-256 hashes. The proof depends on the previous catalogues and mathematical reductions. The new graph computations have no Lean formalisation.

## Stronger conclusion for arbitrary tens

**If a ten v has e = 38, some ten x nonadjacent to v has sₓ ≥ s + 2.** In particular every ten within one unit of the greatest neighbourhood weight has e ≤ 37, with no tie convention.

Assume otherwise. The degree bound still gives maximum seven, so the same 96,239 representatives suffice. This time use all 265 profiles with ten-pivot and e = 38 from censusDomain.csv, including one removed by the later synchronisation. Impose sₓ ≤ s+1 on tens in R only. Drop the tied link-size test. No extremal choice is required.

| Stage | Remaining representatives |
|---|---:|
| Compatible weight profile | 81,887 |
| Local exchanges and pivot propagation | 29,134 |
| Joint exchanges | 2,455 |
| Local exchanges at the larger orientation budget | 384 |
| Joint exchanges with owner restrictions | 2 |
| Simultaneous contact embeddings | 0 |

The first joint test uses the same budget as above. On its survivors raise the orientation budget to 100,000 and use the stronger joint test from the transfer proof. In particular the selected rows must respect contact counts and the sum of their minimum owner weights cannot exceed s. For the last two graphs use incidence.py and contactTriples.hpp. At any vertex with two or three contacts, the entire selected contact pattern must occur together in an embedding of the residual neighbourhood in a single admissible full link. The test allows unused contacts and retains candidates on search exhaustion.

The two remaining graphs before this last test are in last38.txt. The earlier checkpoint candidates38.txt contains the 2,455 representatives. Each record starts with e and the charge cap and then lists twelve adjacency masks. The broad replay starts from the links. The short replay starts from candidates38.txt and checks only the later stages and numerical consequences.

    bash replay38.sh --broad
    bash replay38.sh --short

## Consequences for the profile table

Starting from any 38-edge ten, repeatedly choose a nonadjacent ten improving s by at least two while e remains 38. Strict increase forces termination at a ten with e ≤ 37. Both endpoints have at least one nonadjacent ten, so each has at most f−2 adjacent tens, where f is the total number of tens. The endpoints need not themselves be nonadjacent after several steps. The script domain38.py checks for a possible terminal profile in the same degree population. This eliminates five arbitrary 38-edge profiles. It leaves the lower edge counts untouched.

| Pivot choice | Previous profiles | Remaining profiles | Remaining at 38 |
|---|---:|---:|---:|
| Maximum s, then minimum e | 8,448 | 8,375 | 0 |
| Minimum e, then maximum s | 9,933 | 9,854 | 0 |
| Arbitrary ten | 10,754 | 10,749 | 259 |
| Maximum e at degree nine when there are no tens | 186 | 186 | 32 |

These are overlapping choices of pivot and necessary conditions only. The new file is domain38.csv. The 259 arbitrary profiles are not claimed realisable.
