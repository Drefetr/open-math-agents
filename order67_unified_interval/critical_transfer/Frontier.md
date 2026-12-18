# Eight further exclusions at order 24

**Round-two update.** [RoundTwo.md](RoundTwo.md) now excludes all 23 populations below. [J.md](J.md) collects the additional local checks, including an independent argument for 106 edges. Use [Interface.md](Interface.md) for the new order floor.

**Round-one theorem.** Let G be a K₄-free graph of order 67 with no safe fourteen-set and 33–43 highs. If an edge-minimal noncolourable subgraph Q of the marked graph has exactly 24 nonisolated vertices, then Q has maximum degree ten, **106–108 edges**, and more triangles than edges. Write M for its edges, a,b,f for counts at degrees eight, nine and ten. The following list of 23 populations is necessary, with b=2(M−96−f) and a=24−b−f.

| M | f | Minimum triangles | Ten profiles retained |
|---|---|---|---:|
| 106 | 1–7 | 107 | 151 |
| 107 | 1–10 | 108 | 371 |
| 108 | 4–9 | 109 | 330 |

[frontier.csv](frontier.csv) gives the 852 remaining local profiles. The last column retains the inherited possible-maximum flag. Individual profiles and populations are upper bounds on the domain. No graph realising one of them is asserted. This step alone gives a lower bound of 24 on core order.

## Inputs

Use [the transfer](README.md), [order-43 dependencies](Order24.md) through 44ThreeHeavy, the [exclusion at maximum nine](Sender.md) and the [strict triangle bound](Strict.md). These eight additional exclusions only require the original rank bound T≥M. Use [link precolouring](TenPrecolour.md) with [the prescribed two-edge path](Path18.md). None of these new link tests use the exterior.

Use the labelled links in links19.txt, numbered from zero. For degree n, let m be the bit mask of heavy neighbours (degree nine or ten), f₀ the submask of tens, h and k their sizes, j=h−k, s=h+k and t the number of link edges. The starting masks are the local restrictions in 43No104 and 44ThreeHeavy.

* Require 10≤t≤16, s≤21−n and every link degree five to occur at a heavy position. At an eight, a position of degree four is heavy. At a nine, degree five needs a ten.
* At eights and nines use marks23.txt. Exclude the masks in removed for k=0, and the labelled choices in removed.pairs and removed.two. At eights require h≥4 or k≥2. At k=0 require all nines or exactly one eight at a degree-two position of link 3 or 4. At nines require t−s≤10 and at k=0 require h≥3 with t≤12 at h=3.
* At tens require t≥11, h≥3, k≤4, k≤2 at s=10 and k=1 at s=11. Require t−s≤11 with h≥4 at equality. At most 28+s−2t eight positions of link degree two see an eight there. For t≥14 and h≤6 require the mask in kept40.txt. Remove the labelled records in removed42.txt and removed44.txt. At h=3 the latter test excludes the heavy mask for every ten submask.

For each population retain rows passing the local minimum M test and fitting the multiplicities including the root. At tens require the profile in tenPrecolour.csv, allowing both values of the maximum flag.

## Matching the two ends of an edge

Record all counts by degree class (8,9,10). Write p(x) for the three counts in the neighbourhood of x and c(x,y) for the counts of common neighbours. For a position y in the link at x, its label is the degree of y and c(x,y). These are readable locally. For each incidence xy retain the multiset of labels on the positions adjacent to y there.

First remove rows without a reverse incidence having the same common counts and exchanged endpoint degrees. Then require a reverse choice for each xy, with the following properties. All vector comparisons are componentwise with N=(a,b,f).

1. The two neighbourhoods have union counts p(x)+p(y)−c(x,y) ≤ N.
2. Their lists of common positions admit a bijection. Matched positions must have equal degree. For a candidate match z, the two endpoint links give c(x,z) and c(y,z). Some remaining row at z must have adjacent positions with the prescribed labels for x and y.
3. For that same third row, put C=c(x,y)+c(x,z)+c(y,z). The three common-neighbour sets are disjoint by K₄-freeness. Thus C ≤ N and p(x)+p(y)+p(z)−C ≤ N by inclusion-exclusion.

The checker starts with the empty mask and adds one available compatible position at a time, retaining all reachable masks. Equal labels still have different indices. Every actual graph supplies a matching and third rows. Repeating deletions to stability therefore retains all realised rows.

| M | f | Before matching (8,9,10) | After matching (8,9,10) |
|---:|---:|---|---|
| 105 | 1 | 71, 589, 105 | 1, 1, 0 |
| 105 | 2 | 589, 3557, 135 | 1, 1, 0 |
| 105 | 3 | 2219, 12594, 142 | 1, 1, 0 |
| 105 | 4 | 4389, 22364, 142 | 0, 0, 0 |
| 105 | 5 | 5909, 25185, 142 | 0, 0, 0 |
| 105 | 6 | 6219, 18243, 142 | 0, 0, 0 |
| 106 | 9 | 2461, 1540, 561 | 0, 0, 0 |
| 106 | 8 | 5603, 13777, 3038 | 2394, 134, 943 |

The first seven rows require a ten but have none. The last row is settled next.

## Integer certificate at (12,4,8)

Give each vertex one million times its number of incident triangles. Add the following signed prices from fees106_8.txt. Each line ends in the price. Missing prices are zero before the rounding correction.

* A five-integer key is the lower and higher endpoint degrees followed by the common counts. Add its price at the lower degree and subtract at the higher. Omit equal-degree edges.
* A nine-integer key is a root degree followed by the two four-entry labels on a link edge, in increasing lexicographic order. Add that price **plus one** to the root. This one-unit correction covers numerical rounding. The proof checks the corrected integers directly.

For each ordered triangle corner in the remaining lists, try every common-count vector on the opposite side offered by both other corners, with the required endpoint labels. Discard only sums C exceeding N. All 3,872 ordered checks give a nonnegative total across the three corners. Edges cancel. Therefore the total score is at least 3,000,000 T. Taking the maximum over each list gives

    318,000,000 ≤ 3,000,000 T
                ≤ 12·751,345 + 4·25,164,430 + 8·25,788,501
                = 315,981,868.

This is impossible. The prices were found numerically. Their verification uses only integer arithmetic and requires no optimiser.

## Reproduction

Run `bash replay.sh` and `bash replayTen.sh` here with GNU utilities, g++ supporting C++17, Python 3.11+ and NumPy, assertions enabled. The latter checks the imported file hashes, both path lemmas, all pattern minima, matching, prices, and the two CSV outputs. It also independently compares every surviving labelled row by a NumPy implementation of the local tests. The path-18 run reports 507,453 labellings, 4,567,077 headless and 15,515,026 directed tests. The respective initial failures 38 and 216 are covered by the extra cases, including the two pivot changes.

For the inherited inputs use the 44ThreeHeavy continuation snapshot of `order67_exclude43`. The link and mask files links19.txt, marks23.txt, kept40.txt and removed44.txt are copied directly, as is ten44.csv. Regenerate the other historical exclusion lists in a fresh scratch directory from that snapshot with these commands.

    d=$(mktemp -d)
    python3 -B coverage37.py "$d/removed" "$d/ten"
    python3 -B orbits38.py "$d/removed.pairs" "$d/todo"
    python3 -B coverage39.py "$d/todo" "$d/extra" "$d/keep" "$d/ten3"
    cat "$d/extra" >> "$d/removed.pairs"
    python3 -B extra39.py "$d/removed.two"
    python3 -B expand40.py jobs40.txt "$d/new"
    cat "$d/new" >> "$d/removed.two"
    python3 -B coverage42.py jobs42.txt "$d/removed42.txt" "$d/rest42.txt"

These inputs and the earlier global reductions retain their original proof dependencies. The script checks local consequences and does not regenerate the large historical graph censuses. Transfer.lean was checked with Lean 4.33.1. The graph generation, precolouring and matching results here are outside Lean.
