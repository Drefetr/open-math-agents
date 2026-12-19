# Independent one-bare restoration search

This checks the second base family in [Saturation.md](Saturation.md). The ambient hypotheses and the imported cost-17 classification there apply. Assume B = 2, e ≤ 22, a safe exterior eight of cost 17, and exactly one ambient bare edge in its eight missed vertices F. At least 16 private vertices remain after covering the other bare edge. Each has its unique bare spoke to one of the eight labels and edges to F given by a safe mask. No retained bare edge inside A lies outside F.

Run from `order67_unified_interval/` with GNU C++17 and assertions enabled.

```sh
(
  set -eu
  binary=$(mktemp integration/round4/onebare.XXXXXX)
  trap 'rm -f "$binary"' EXIT
  g++ -O3 -std=c++17 integration/round4/OneBare.cpp -o "$binary"
  "$binary"
)
```

[OneBare.cpp](OneBare.cpp) is standalone. It reads no previous enumeration, graph list or profile output. Its main change to the search is a table that bounds all possible final degree assignments at every partial profile.

## Exhaustion of the base graphs and groups

Start from the bare pair 0,1. A new neighbourhood must be safe in the current base, preventing both a four-clique and a common neighbour of the bare endpoints. A safe five extends to a forbidden six exactly when it meets that neighbourhood independently. Require the new vertex to have maximum degree among the non-endpoints. Every valid base can be generated in reverse order of such deletions. Canonicalisation sorts non-endpoints by degree and minimises the adjacency tuple over ties and both endpoint permutations. The bare pair is preserved. This gives 1,348 order-eight classes.

For each base store the safe subsets of each size in a single 64-bit word, one bit per subset. The program rechecks these sizes. Each mask lists the subsets it meets independently. Try every unordered pair of masks with repetition for one group. Two members meeting a common safe five independently would give fourteen by dropping just their label. Similarly test three members against safe fours and four members against safe triples, always retaining all the smaller subset tests. No fourth member passes.

If two groups are used, take any t ≥ 4 members among them, using both. For each safe (8−t)-subset meeting all masks independently, dropping two labels requires a triangle. It must use two members of different groups and a shared neighbour in that subset. A cross edge can only occur for an independent intersection of their masks by K₄-freeness. The bitset test rejects if any such subset avoids the union of all eligible intersections. This necessary test does not require joint realisability of the edges.

## Degree budget

For base vertex i let fᵢ be its degree in F and hᵢ its total hits in the group masks selected so far. The partial degree fᵢ+hᵢ is at most 12. Also fᵢ plus the sum of hits beyond the first in each group is at most five. Indeed the selected neighbours of i together with the labels of all groups missing i are safe.

At i write zᵢ for its full internal degree minus eight, **subtracting also the incidence of the second bare edge if present there**. The subtraction matters because the discarded vertex might have a bare edge into F. The adjusted degrees still dominate all partial degrees. Each zᵢ lies in 0 through 4, and the first two are at least one since both endpoints have at least eight internal marked neighbours as well as the bare pair. The sum on F is at most e+2 ≤ 24 by counting marked excesses plus just the two incidences of the base bare edge. The local neighbour test remains necessary because decreasing degrees reduces its left side and increases its permitted cap. The adjustment is purely numeric. No ambient labels change.

The table uses all 5⁸ lower-bound vectors. At index ℓ maximise

    64 + Σ zᵢ − Σ fᵢ

over integer vectors z ≥ ℓ with the bounds just given and the local inequalities

    Σ_{j adjacent to i in F} zⱼ ≤ (14,13,12,10,4)[zᵢ].

The imported local inequalities are identified in [Saturation.md](Saturation.md). This maximum bounds the cost of the entire mask list. The program evaluates the table downwards in base five. A feasible vector strictly above ℓ increases at least one coordinate, so is counted by one immediate successor. If any successor is feasible it beats the corner ℓ in total cost. Otherwise test the corner itself, returning −1 on failure. During search the index is ℓᵢ = max(0,fᵢ+hᵢ−8). Thus a true completion is covered at every node, including any untested singleton groups.

The packed state stores a degree in the low half and the second five-unit count in the high half of each byte. Adding one group raises them by at most three and two respectively. From valid upper bounds 12 and 5 this remains within 15 and 7. Adding two to each high half detects values at least six by the top bit. Once that test passes, adding three to each low half changes the high half's bottom bit exactly at low values at least thirteen. Neither operation carries across bytes.

## Family search and result

There are at least eight units beyond the first member per label. Retain exactly eight by trimming groups, dropping singletons. Try every t from zero to four triples and 8−2t pairs. Take triples first, using nondecreasing (cost, masks) order within a size and allowing repeats. Retain all candidate groups compatible with every choice so far. At each step the first candidate cost for a size lower bounds its remaining costs. When testing a particular later candidate, reserve that cost once and the least still possible cost for each other group of its size. As the tested cost increases the first budget failure permits ending the loop. Degree and repeat failures persist under extension.

The counts below refer to groups passing the initial per-vertex five-unit test and to visits at entry to the family recursion. These intermediate counts depend on the search order. No branch reaches zero outstanding units. This closes the one-bare subcase without a further cross-edge search. The result is conditional on the historical graph inputs and has no Lean formalisation.


    one-bare bases 1348
    size 2 groups 440951 enabled 1313
    size 3 groups 6130 enabled 311
    visits at remaining targets 8 through 0 6565 116053 1810010 7416248 20321746 66291851 219093155 76091952 0
