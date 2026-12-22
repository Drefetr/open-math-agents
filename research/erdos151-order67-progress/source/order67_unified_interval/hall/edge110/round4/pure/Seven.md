# Restoring seven cheap labels at two bare edges

Assume the order-67 safe cap thirteen, K₄-freeness, a 25-set A with minimum induced marked degree eight, induced marked excess 20 and exactly two internal bare edges. Write Y for its complement and assume every edge meeting Y is bare. Keep the original labels throughout. The proof uses the internal degree and neighbour bounds from [Local](../../../../critical_transfer/round3/Local.md). It does not depend on the critical excess, the degree shortfall or X.

This check reduces a putative independent seven of vertices of Y with at most two contacts apiece to a list of bases with eleven missed vertices containing both bare edges. For the remaining search use the same seven-pair test below with both bare edges already on the base.

## The pair targets

By [RestoreSeven](../../../../active_contacts/round3/RestoreSeven.md), an independent seven costs at least fourteen contacts. Thus each label has two. Let F be the base of z vertices in A missed by all seven labels and let b count its internal bare edges. Every safe set in F has order at most six. Thus 11 ≤ z ≤ 12 by the same reference. If z = 11 all fourteen contacts are distinct. If z = 12 exactly two labels share one contact, so five labels still have two private contacts each. At each label those two contacts are nonadjacent by bareness.

Remove at most one group per internal bare edge outside F by dropping a group containing an endpoint whenever the edge would otherwise occur on F and the retained groups. Retain the following number of pairs.

| z | b = 0 | b = 1 | b = 2 |
|---|---:|---:|---:|
| 11 | 5 | 6 | 7 |
| 12 | 3 | 4 | 5 |

Edges from retained pairs into F and between pairs are marked. Restoring the two members of a pair after dropping its label introduces no contacts to any remaining label.

## Generation of F

[Census.hpp](Census.hpp) adapts the saturation and deletion search of [RestoreSeven.cpp](../../../../active_contacts/round3/RestoreSeven.cpp), using the [Caps](../../../../pure_neighbourhoods/five/Caps.md) saturation enumerator and explicit isomorphism test. For bare-free bases the safe cap is a triangle-free cap. Complete each graph to a saturated K₄-free graph, then generate all subgraphs retaining this cap. A deletion causing failure can be discarded permanently, and any newly triangle-free seven contains both endpoints of the deleted edge. Recursing with earlier eligible edges covers all deletion sets. At orders 9 through 12 there are 11,005, 9,133, 403 and 8 bare-free classes.

To obtain each bare edge in turn, append a vertex with exactly one new bare neighbour. Every graph needed has this ordering by deleting a bare leaf twice if necessary, including when the edges share a centre. Each proposed neighbourhood must be safe, fit the degree-six cap at all vertices and have the new bare neighbour isolated in it. Every safe six already present must meet this neighbourhood in an edge or contain the bare neighbour. Otherwise it extends safely by the new vertex.

[census.cpp](census.cpp) generates the (11,2) bases starting from order nine. To retain both labels during isomorphism checks it adds one auxiliary vertex per bare edge adjacent to those two endpoints and allows these auxiliary vertices to map only to auxiliary vertices. It compares by explicit adjacency-preserving bijections, using hash buckets only to select comparisons. This gives 357,102 representatives from 3,369,833 visits. After two header lines the output gives the eleven adjacency masks and two endpoint masks in decimal with vertex zero at the least significant bit.

## Restoring pairs

Use the neighbourhood of each private member in F as its mask. A mask is safe. The following tests apply simultaneously.

1. The two masks in each pair cannot both meet a safe six independently. If they did, the safe six together with the two members and six retained labels would be safe.
2. For any two chosen pairs and any safe five meeting their four masks independently, there must be a triangle on the five and the four members. Otherwise they join the remaining five labels. Such a triangle requires an edge between the pairs with a common neighbour in the five. The entire intersection of the masks of those endpoints must be independent by K₄-freeness.
3. At each base vertex v, its degree in F plus the number of pairs both of whose masks contain v is at most six. Indeed the neighbours in F and both members of every such pair belong to the safe neighbourhood of v. Retaining all labels except those of these pairs proves the assertion.
4. The total number of mask occurrences is at most 8z + 20 + 2b − 2|E(F)|. All counted incidences in the partial degree sum on F are marked except for the two ends of each of the b bare edges there. The induced marked excess outside F is nonnegative. Thus any bare edges outside F need no further allowance.
5. Partial degrees are at most twelve. The positive parts of their excesses above eight sum to at most 24. At a vertex with partial degree d use the neighbour bound 14, 13, 12, 10, 4 for max(8,d) equal to 8 through 12 respectively. Apply this to the sum of positive partial excesses of its neighbours in F. These bounds weaken monotonically when edges are omitted.

[Small.cpp](Small.cpp) covers all keys except (11,2). It enumerates mask pairs with repetition, sorts by number of occurrences, and recursively chooses a multiset of pairs meeting the tests. Any pair may cost at most the budget less the cheapest possible remaining costs. At subsequent steps all later costs are at least the current cost. No actual choice is lost by the ordering. [Small.txt](Small.txt) lists visits by number of pairs still needed, from seven down to zero.

Exactly three terminal visits occur, all at (11,0) with the entire occurrence budget spent. In each the partial degree sum on F is 108. Therefore no further marked edge can run from F to either of the two omitted pairs. One omitted pair has at most one bare edge to F. Delete its endpoint in F if present, leaving at least ten vertices with no bare pair. By the cap-five bound of nine in Caps they supply a safe six. Restore the omitted pair to that six alongside the other six labels, producing a safe fourteen.

## Replay

Run from this directory with GNU C++17 and assertions enabled. The base file is temporary.

```sh
g++ -O3 -std=c++17 Small.cpp -o /tmp/cheap-small
/tmp/cheap-small | cmp - Small.txt
g++ -O3 -std=c++17 census.cpp -o /tmp/cheap-census
/tmp/cheap-census > /tmp/cheap-bases.txt
sha256sum /tmp/cheap-bases.txt
```

The expected SHA-256 is `730ad644015cbd1e9c5725155f04a744ca1c6a40529119969fba94758c28088a`. These are exact finite checks of necessary conditions outside Lean. The base file alone certifies no extension or exclusion at (11,2).

## Transfer to the two-bare order-eleven search

At (11,2) every vertex of A outside F belongs to a selected pair. Thus the final partial degree on F is exact. Let d be a current partial degree at v, r the number of selected pairs counted twice at v and h the number of pairs still to come. If a is the number of bare edges at v inside F, the following is necessary.

    d + h + min(h, 6 − deg_F(v) − r) ≥ 8 + a

Indeed the remaining pairs can add one each, with second contacts limited by test 3. The sum over F of max(d, 8+a) − 8 must be at most 24.

The open sets tested in items 1 and 2 can be represented as bit sets indexing safe sixes and fives respectively. Start with all sets open for the empty mask. When inserting i into a mask, delete from the open list precisely those sets containing i and a neighbour of i in the old mask. This preserves the test for meeting the mask independently. For item 2 intersect the four open lists and delete every set meeting any eligible mask intersection. A nonempty remainder forbids the two pairs.

[SevenPair.cpp](SevenPair.cpp) implements this last search. It reads the census file, enumerates safe masks in increasing size and tries unordered pairs in increasing total cost. A first feasible cost c requires 7c within the budget. Once the minimum is known, six copies of that minimum bound the cost of the other six pairs. During recursion, if a candidate is chosen at cost c with t pairs including it yet to fill, a possible later cost p must satisfy p+(t−1)c ≤ the remaining budget before choosing c. The list is intersected with the compatible suffix, including the chosen index when compatible with itself. Mask and pair repetitions therefore remain available.

The full run gives the following counts. A prefix with remaining pairs is counted on entry to the recursion with a nonempty candidate list. An empty list is already a failure.

| Pairs still needed | Prefixes |
|---:|---:|
| 7 | 294,040 |
| 6 | 7,057,685 |
| 5 | 10,972,691 |
| 4 | 2,559,921 |
| 3 | 1,620,811 |
| 2 | 3,317,526 |
| 1 | 1,171,237 |
| 0 | 0 |

The direct replay after generating the file above is

```sh
g++ -std=c++17 -O3 -march=native SevenPair.cpp -o /tmp/cheap-seven-pairs
/tmp/cheap-seven-pairs < /tmp/cheap-bases.txt
```

[Replay.py](Replay.py) divides the same ordered list into residue classes by zero-based index, checks each class size and adds the counts. No seven pairs extend any of the 357,102 bases. This proves that the entire cheap exterior has independence number at most six. Every B=2 population in [Populations.csv](Populations.csv) has at least 23 cheap vertices, contradicting R(3,7) ≤ 23.
