# Order 67 · Exchange demand and the six-regular family

Work under the [37-edge reduction](Order67Family37.md) for a hypothetical 44-high example. Choose a ten v of the 23-vertex critical core Q maximising neighbouring weight s, then minimising the number e of edges in the residual R. Write S for the ten neighbours of v and t for the number of edges in S. A vertex has weight equal to its degree in Q minus eight.

**Result.** At e = 36 the six-regular case is excluded. The remaining residuals have maximum degree seven or eight. Two of the 336 maximum-weight profiles disappear entirely. The other 334 are necessary numerical possibilities only. The 44-high exclusion is open.

## An exchange bound for all three families

Let dᵢ, wᵢ and cᵢ denote the residual degree, weight and number of neighbours in S of a vertex i of R. Then cᵢ = 8 + wᵢ − dᵢ ≥ 2. For a vertex u of S write Mᵤ = N(u) ∩ R. Every row has size between three and seven. Its charge is |Mᵤ| − 3. The total charge P equals 40 + s − 2t. Consequently the sum of the twelve contact counts is 30 + P.

If nⱼ counts vertices of residual degree j, degree balance at 36 gives

    n₇ + 2n₈ = n₅ + 2n₄ + 3n₃.

For two contacts both are exchange centres. For three contacts at least one is. Thus a guaranteed number of centre obligations at i is

    bᵢ = max(0, 4 − cᵢ) = max(0, dᵢ − 4 − wᵢ).

These are lower bounds since larger contact sets can also have centres. Summing the positive parts gives an exact identity for this guaranteed demand

    Σ bᵢ = 18 − P + E,       E = Σ max(0, cᵢ − 4).

A deficit only adds to E once the vertex has more than four contacts. For example, a degree-five ten adds one while a degree-five nine adds zero. The identity still holds at other edge counts with the same ten-pivot reduction.

Mark i if deleting it from R misses every signature in the published eleven-vertex exception list. The [exchange proof](Order67Transfer.md) then requires each centre row through i to have size at least four. Otherwise the exchanged vertex is removable and the orientation extends. Set X equal to the sum of bᵢ at unmarked vertices. These obligations are omitted even if they might actually consume charge. If H rows have positive charge, their total size is P + 3H, and a row covers at most one obligation at each of its members. Therefore

    18 − P + E − X ≤ P + 3H ≤ 4P.

In particular 5P ≥ 18 + E − X. This includes degree-eight vertices, both possible degrees of heavier vertices at residual degree seven, and the contribution of the low-degree positions. At six-regularity E vanishes and the demand before subtracting X is exactly 18 − P.

## Applying the bound before enumerating weights

The generator starts separately at maximum degree six, seven and eight. For degree eight only t = 20 is possible by the preceding proof. For degree six, total degree 72 forces regularity. Generate the admissible induced bases by deleting contacts containing an edge from all full links as in [the dense census](Order67Census.md). At degree eight each internal neighbour must have an internal common neighbour because the two contacts are adjacent. The bound on base edges is 36 − d − (11 − d)d. The base counts are 38, 105 and 279 respectively.

Use the preceding root comparison at each maximum degree. The new symmetry restriction orders the attached masks first by size and then by numerical value, both decreasing. Whenever two base vertices still have identical open neighbourhoods in the partial graph, use the higher bit first if a new mask distinguishes them. To see completeness, choose a lexicographically greatest sequence of masks among relabellings by base automorphisms and reorder the attached vertices. Swapping the two identical positions fixes all earlier masks. If the lower bit appeared alone, the swap would increase the sequence, even after sorting again. For regularity also require each earlier vertex to be able to reach degree six using the remaining vertices. The direct screen uses 4,000 nodes. Successful orientations are verified. Timeouts retain the input.

| Maximum degree | Completed labellings | Local and root checks | After direct screen | Representatives |
|---:|---:|---:|---:|---:|
| 6 | 12,863 | 3,065 | 1,183 | 319 |
| 7 | 25,372,661 | 6,383,023 | 2,010,922 | 1,313,455 |
| 8 | 13,930,275 | 7,230,063 | 2,275,853 | 1,447,132 |

For each representative, group positions by degree and deletion mark. A dynamic programme tracks the number of nines and tens used and minimises the sum of bᵢ over marked positions. At each position try weights from max(0,dᵢ − 6) through two. The first screen checks only that the required counts are possible and the degree-eight restriction holds. The earlier degree-seven bound uses r marked vertices of degree seven and z residual tens, requiring max(r,2r−z) ≤ 4P. The next screen uses the new minimum against 4P.

To improve H, enumerate the two heavier classes on each compatible pivot link. Honour the forced heavy positions from tenEnds.txt, the row sizes 7 + wᵤ − deg_S(u), and at each ten in S the weight of v and its neighbours in S. Use the largest H across possible markings. Finally minimise the same demand using only weights supported by the induced link signatures at each position. For exactly two contacts require a common internal neighbour on every incident internal edge. These relaxations may count many impossible combinations.

| Maximum degree | Basic | Earlier degree-seven bound | All degrees | Owner capacity | Compatible links |
|---:|---:|---:|---:|---:|---:|
| 6 | 107,184 | 107,184 | 104,047 | 103,083 | 99,292 |
| 7 | 439,773,488 | 431,720,458 | 397,084,468 | 376,268,640 | 357,581,848 |
| 8 | 171,638,622 | 169,766,979 | 146,008,125 | 132,551,593 | 122,662,198 |
| Total | 611,519,294 | 601,594,621 | 543,196,640 | 508,923,316 | 480,343,338 |

The unit is one representative paired with one numerical profile. Counts are cumulative. The generalised demand and owner capacity remove 92,671,305 pairs beyond the earlier bound. The compatible-link test removes another 28,579,978. The separate six-regular proof below removes that entire branch.

The profile index in balance36.csv is one-based in the rows of domain37.csv with choice heavy10 and residual_edges equal to 36. Profiles 1 and 17 have no degree-seven or degree-eight survivor. They have degree populations (16,6,1) and (17,4,2), both with s = 0 and t = 20. Only these pivot profiles are removed, with no exclusion of either population at other parameters.

## Closing the six-regular branch

The branch proof starts again from all 319 representatives and all 336 profiles. It does not rely on the aggregate screen to discard a graph. In particular the two profile deletions are made only after this proof.

| Test | Remaining |
|---|---:|
| Reordered direct orientation | 137 |
| Initial degree assignment | 137 |
| Local exchanges | 79 |
| Joint centres and owner types | 19 |
| Simultaneous embeddings of selected contacts | 9 |
| Support for every contact at eights and nines | 2 |
| Integer certificates | 0 |

The direct orientation test tries eight deterministic orders with 5,000 nodes per order. Then use the earlier [joint tests](Order67Family37.md) with 100,000 nodes for the exchange orientation. An exhausted joint search retains the possibility. The support pass is an additional necessary test.

### Propagating support for a whole contact set

At residual degree six every core eight has two contacts and every core nine has three. Enumerate every possible row mask and owner weight, imposing the previous triangle, weight, codegree, rooted link and pivot tests. A ten owner already sees the pivot, so its row has weight at most s − 2. A residual ten cannot take an owner whose weight exceeds its remaining neighbouring allowance.

For each eight or nine, incidence.py gives whole tuples obtained by embedding its internal neighbourhood into a full link. Each contact specifies its degree within the contact set and its mask on the internal neighbours. The positions of maximum contact degree are exactly the centres for these two- and three-position sets. A centre must pass the direct exchange and rooted tests. At a marked position its exchanged neighbourhood cannot be removable.

Delete tuples with an unsupported position. Delete a row type if at any incident eight or nine it cannot occur in any surviving tuple. Iterate to stability. The implementation may use different witnesses at different positions and does not impose distinctness of all witnesses. Every actual tuple and row type supports the others, so none can be the first deleted in a genuine completion. The test leaves the two graphs in pair36.txt.

### A weighted bound for alternative conflicts

For each graph enumerate verified choices of heads using clauses12.cpp. Each choice gives a clause of alternative four-vertex conflicts. Some row must contain at least one alternative or the head colouring extends, by [the original orientation argument](Order67Exclude44.md). Neither graph has a clause with just one alternative in this search.

Assign nonnegative integer weights to selected clauses. For a triangle-free row M let V(M) be the sum of weights of clauses it satisfies, counting a clause only once even when it contains several alternatives. If V(M) ≤ K(|M| − 3) for every allowed row, all the clause weights together sum to at most KP. The file certificates36.txt gives the selected zero-based indices in the lexicographically ordered distinct clause lists and their weights.

| Graph | Distinct clauses | Weighted clauses | Total weight | K | Required P |
|---:|---:|---:|---:|---:|---:|
| 1 | 79,974 | 54 | 11,053,656 | 1,000,001 | ≥12 |
| 2 | 24,616 | 47 | 13,699,260 | 1,000,001 | ≥14 |

All 336 profiles have P ≤ 10. A numerical linear programme helped find weights. The verifier uses only integer operations, rebuilds the clauses and checks all triangle-free masks of sizes three through seven. In particular every zero-charge mask must have zero value. No optimality assumption or numerical solver is needed for the exclusion.

## Verification and remaining work

Run in order67_exclude44 alongside the preceding proof directories and catalogues, using GCC C++17 with assertions enabled, Python 3.10+, GNU utilities and Bash.

    bash replay36.sh
    bash replay36.sh --regular

The first command starts at the full links for all three branches. The second starts at regular36.txt and checks the six-regular exclusion only. To check just the final certificates use

    g++ -O3 -std=c++17 verifyCost36.cpp -o /tmp/verifyCost36
    /tmp/verifyCost36

The original generation and the degree screens were run in stages. The regular generation was repeated and the regular checkpoint replay matched the hashes. The nonregular branches have undergone the stated necessary screens only. The remaining counts are 334 profiles at maximum residual degree seven and 117 at degree eight. These overlap. There are 334 distinct remaining maximum-s profiles at 36 and 8,189 across 28–36. Other pivot choices in domain36.csv are unchanged. The new proof is computer-assisted and has no Lean formalisation.
