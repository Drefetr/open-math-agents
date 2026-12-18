# Order 67 · Through the 34-edge boundary

Assume the [44-high hypotheses](Order67Exclude44.md). In the maximum-ten branch choose H maximising neighbouring weight s and then minimising residual edge count e. Use t for the number of edges in the link S and R for the remaining twelve vertices other than H.

**The chosen H satisfies 28 ≤ e ≤ 33, with maximum residual degree at least six.** The same edge interval holds for the minimum-edge ten M. The degree-five exclusion below is at H. The degree-six exclusion at 34 works for every ten. The prior upper bound at H is from the [35-edge census](Order67Seven35.md).

## Symmetries and coverage

Use [the rooted generation](Order67Census.md) with root degree d equal to the residual maximum. Project the internal neighbourhood of the root from every admissible link by removing a contact set containing an edge. For d = 5,6,7 the base thresholds at e = 30,36,35, respectively, impose no lower bound on the number of base edges beyond zero. For d = 8 use the [four-edge bound](Order67Eight35.md). No degree below five can give 28 edges. Maximum degree five is possible only through 30 edges.

Label the outside vertices other than the root in decreasing order of their masks on the base, comparing first cardinality and then integer value. Among choices of labelling under automorphisms of the base, take a maximum sorted mask sequence. At each step enumerate the subgroup fixing the previous masks. An image of the next mask under this subgroup cannot be larger, since after reordering it would improve the sorted sequence. All choices of edges among the outside vertices remain available. The subgroup is computed by testing each permutation on the base adjacency matrix. With n vertices unplaced, a position of current degree r must contribute at least max(0,d−r−n) to the final deficit 12d−2e. In a range use the deficit at the lowest allowed edge count. The remaining generation and the checked fast orientation search follow [the seven case](Order67Seven35.md).

| e | d | Bases | Completed labellings | After local tests and root order | After orientation | Representatives | After packing |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 28 | 5 | 14 | 30,286,738 | 2,001,008 | 300 | 84 | 0 |
| 29 | 5 | 14 | 3,606,651 | 354,079 | 347 | 101 | 0 |
| 30 | 5 | 14 | 86,108 | 12,663 | 45 | 21 | 1 |
| 34 | 6 | 38 | 6,701,123 | 862,916 | 27,052 | 17,420 | 40 |
| 34 | 7 | 105 | 142,899,441 | 36,576,106 | 273,392 | 236,578 | 8 |
| 34 | 8 | 279 | 45,271,659 | 17,736,773 | 33,671 | 31,336 | 1 |

A second degree-six run with the older symmetry rule gave 12,510,085 completed labellings and the same ordered 17,420 representatives.

## Budgets and final tests

With P = 40+s−2t the [contact table](Order67Contact35.md) gives P ≤ 82−2e at H for 28 ≤ e ≤ 35. At 34 edges an arbitrary ten has P ≤ 20. Use the separate [packing verifier](Order67Finish36.md) with targets 27,25,23 for degree five in increasing order of e, 21 for degree six, and 15 for degrees seven and eight. For the last two degrees all nine remaining representatives pass the initial weights against 634 H profiles, but none passes [local transfer](Order67Transfer.md) with 100,000 nodes for a direct exchange. No tied-link table of degree seven is used at eight.

The 41 remaining representatives of degrees five and six are excluded by integer weighted orientation certificates. A useful improvement on [the charge certificate](Order67Near35.md) is to price the following resources simultaneously.

| Resource used by a row M | Maximum total over all rows |
|---|---:|
| One row | 10 |
| Charge, equal to the size of M minus three | P bound for the case |
| Containing position i | 10 − d_R(i) |
| Containing both endpoints of an edge ij in R | 5 − common neighbours of i and j in R |

The last two are the degree and edge-codegree bounds in Q. Assign a nonnegative integer price to each resource. Give selected orientation clauses positive integer weights. The value of a row is the sum of weights of clauses it meets, counting each clause at most once. Check every triangle-free mask of size three through seven and take the largest positive excess of value over price, or zero if none. Increase the price of one row by that amount. Summing over ten rows shows that all clauses cannot be covered if their total weight exceeds the total priced capacity. This final inequality is strict in every case. Repeated masks are allowed.

The files certFive30.txt and certSix34.txt give prices in table order, with positions ascending and edges in lexicographic order of the smaller endpoint then the larger. Each price list is followed by a count and pairs of zero-based clause index and weight. As before, clauses12.cpp regenerates a sorted set of distinct verified clauses. Integer comparisons alone establish validity. Linear programming was used to find the prices. The output columns of verifyHybrid.cpp are graph index, clause count, weighted clause count, total weight, corrected capacity and price increase.

## New profile table

Start with [the triangle reduction](Order67TriangleNine.md). Apply the [forty-walk](Order67TenWalk.md) and [no-centre](Order67Centres.md) restrictions and delete H rows with e ≥ 34. At 35 edges a residual of any ten needs at least one nine or ten by the [degree-six exclusion](Order67Near35.md). Repeat the [two-pivot tests](Order67Contact35.md) to stability. A population missing its H or M witness is impossible.

| Convention | Profiles in domainLayer34.csv | Residual edges |
|---|---:|---:|
| H | 4,827 | 28–33 |
| M | 5,492 | 28–33 |
| Arbitrary ten | 8,091 | 28–38 |
| Maximising nine without a ten | 130 | 35–40 |

Rows are necessary conditions for overlapping choices of pivot. These computer-assisted exclusions are outside Lean. Case 44 remains open.

## Replay

Use GCC with C++17 and 128-bit integers, Bash, GNU utilities and Python 3.10+ with assertions enabled, from order67_exclude44 with its sibling proof directories. The earlier proofs remain dependencies.

    bash replayLayer34.sh --short
    bash replayLayer34.sh
    python3 -B layerDomain.py | cmp domainLayer34.csv -

The first command starts at the packed checkpoints and verifies the final stage. The second regenerates all six censuses and the packing witnesses as well. JOBS controls parallelism. The last command rebuilds the table.
