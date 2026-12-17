# Order 67 with 44 highs · residual edge intervals

Under the hypotheses of [the first reduction](Order67Exclude44.md) and [the neighbourhood deletion proof](Order67Peeling.md), let Q be a minimal noncolourable core on 23 active lows. Fix a maximum-degree vertex v, let S be its neighbourhood and let R be the graph on its nonneighbours other than itself. Write e for the number of edges of R, t for the number in S, B for the total weight, and s for the weight in S. A vertex has weight equal to its Q-degree minus eight.

| Pivot | Order of R | Previous e | New e | Numerical profiles |
|---|---:|---:|---:|---:|
| Any ten | 12 | 19–42 | **26–39** | 13,381 |
| Nine maximising e when the maximum is nine | 13 | 35–43 | **35–42** | 192 |

These are necessary conditions from a computer-assisted proof. The 44-high case remains open. The earlier Lean arithmetic results are unchanged.

## Codegree and the nine branch

For adjacent x,y delete both endpoints and take a good colouring of the remaining edges. The k common neighbours index k shared positions, with a separate spoke to each endpoint. For the link at x with y removed, try every red/blue assignment to its edges. Starting from all spoke strings, remove strings giving a monochromatic triangle on any assigned edge. Project onto the shared positions, keeping all possible projected strings for that assignment as one family. Keep only inclusion-minimal families. This is the published families routine in order67_exchange45/caps.py. We may allow inconsistent assignments on the two sides.

If there are strings on the two sides lacking either a common zero or a common one, give xy the missing colour. This would extend the colouring. Thus for criticality there must be families U,V and a permutation of the shared positions such that **every** pair of strings has both a common zero and a common one. Shrinking families preserves this condition. The empty family is retained as a possible obstruction.

The largest degree in any admissible link is six. At six shared positions the union over rooted links gives 652 distinct minimal families. For each U intersect the sets of strings having both common bits with each member of U. Test whether the intersection contains a permuted V. No pair works. Thus **every edge has codegree at most five**, even at maximum degree ten.

At maximum degree nine the previous cap is four. For each position of degree four in each nine-link, test its families against the pooled order-eight families at codegree four. Failure forces that position to have degree nine in Q. In endpoint44.txt each middle line gives a zero-based link index in link9.L, t and the forced positions. In particular t−s≤15. The unique 16-edge link forces position 7. For a nine with b nines in total, e=20+b/2+t−s and s≥b−14. For b≤14 the new bound gives e≤42, and for b≥16 use t≤16 and s≥b−14. The lower bound 35 still requires a maximising pivot. Only (b,s,t)=(14,1,16) and (16,2,16) remain numerically at 42.

## Sparse residuals at a ten

All residual degrees are 3 through 8. Every neighbourhood contains an edge and is not a spanning star. In particular a degree-three neighbourhood contains exactly one edge. Enumerate nondecreasing degree sequences summing to 2e, placing vertices in this order. Complete each adjacency row by choosing the missing number of neighbours among later vertices. Reject unavailable degrees and require an edge to each later vertex needing all still available positions.

For completeness choose a labelling maximising the upper triangular bit string in row order among all labellings respecting the degree sequence. Two consecutive later vertices of the same degree with identical columns so far must take the earlier one first whenever exactly one is chosen. Otherwise interchanging them improves the first differing bit. Likewise if consecutive rows of the same degree agree on all columns before their pair, the first row cannot be lexicographically smaller on columns after the pair. Their mutual edge is unchanged by the swap. These are the only symmetry tests.

A triangle in a neighbourhood already placed would make a K₄. Two edges already inside a degree-three neighbourhood are impossible. Once at most one neighbour is still beyond the current row, all edges inside the neighbourhood have been decided and the full removability test applies. For every completed graph the head search produced a verified conflict-free orientation. Thus none can be R.

| e | Degree sequences | Completed labellings | Unresolved |
|---:|---:|---:|---:|
| 19 | 2 | 127 | 0 |
| 20 | 5 | 2,939 | 0 |
| 21 | 10 | 30,162 | 0 |
| 22 | 18 | 216,383 | 0 |
| 23 | 30 | 1,327,454 | 0 |
| 24 | 47 | 6,348,401 | 0 |
| 25 | 68 | 22,598,846 | 0 |

Counts include duplicate isomorphism classes. The search limit is 100,000 nodes per input. A timeout would count as unresolved.

## Dense residuals at a ten

For e≥40 the maximum residual degree d is seven or eight. Choose a vertex of that degree at position 11. Its neighbours B₀ occupy positions 0 through d−1. In its full link the deleted contacts in S contain an edge by the enlargement theorem. If d=8 the contacts form one edge, so each internal neighbour has at least one neighbour in B₀ by minimum edge codegree two and K₄-freeness. Generate the possible B₀ up to isomorphism by trying all such deletions from the admissible links and minimising the adjacency representation within degree classes. There are 98 bases at seven and 267 at eight.

Add the remaining 11−d vertices in decreasing order of their neighbourhood sizes on B₀, breaking ties by decreasing mask and permitting repeats. For each mask try every subset of earlier added vertices compatible with the maximum degree and K₄-freeness. An edge between two added vertices requires their common neighbours in B₀ to be independent. With n vertices left and E edges placed, the final count is at most E+nd. If the next base mask has size k and i−d vertices outside B₀ have already been added, the other upper bound is

    E + n k + n(i−d) + n(n−1)/2.

The middle term n(i−d) allows edges to previously added vertices. An earlier exploratory calculation omitted this term. All counts here use the corrected bound and were regenerated from the bases.

Apply removability and the edge codegree cap, then a 4,000-node verified head search. For deduplication, denseCanon.cpp refines cells by vectors of neighbour counts into cells and individualises a remaining cell recursively, skipping identical open neighbourhoods within it. Each output is a relabelling of the input, so equality suffices for safe merging. Only e≤42 goes to this step by the earlier arithmetic bound.

At each vertex x compare the signature of its internal neighbourhood with those in denseTable.py from deleting contacts containing an edge in a full link. The signature lists, for each vertex, the multiset of degrees of its neighbours in the induced graph. The lists are sorted and degree histograms use four bits per entry. Enumerate compatible weights with populations from peelDomain.csv. Require the neighbouring weight bound even when the unknown contacts are the lightest possible in S.

### Charging the exchanges

The row M of u in S consists of its neighbours in R. By the previous proof 3≤|M|≤7. Charge |M|−3 to this row. Summing the S degrees excluding the pivot gives the exact budget

    P = Σ (|M|−3) = 40 + s − 2t.

Retain the largest compatible P for the first test. If R−x misses the signature of every published eleven-position exception, any successful exchange of x for a centre u requires the added u to be nonremovable. Otherwise remove u, orient R−x and restore u and the pendant pivot. Hence every such centre costs at least one unit. At residual degree seven at least one centre is required, and at eight both contacts are centres. For each triangle-free row mask containing x, replace x by u with neighbourhood M minus x. Exclude a centre if removable in the stated situation or if the direct search verifies a conflict-free orientation. For a degree-eight obligation both owners must qualify, so an incident row failing there can be dropped entirely.

Cover the obligations by choosing a still required position and trying each qualifying row through it. Credit one unit at every required position where the row works and subtract its charge from P. A charge p≥1 can cover at most p+3≤4p units. Repeated masks are allowed. The next test repeats this calculation at actual trial weights, so the same rule applies at any position with two or three contacts and a failed deletion signature.

At fixed weights, also enforce these necessary conditions.

* For x with c contacts, let bₓ be its remaining neighbouring weight capacity after R. With j nines and k tens in S its contacts consume at most min(bₓ,min(c,j+k)+min(c,k)). The sum must be at least 3(j+2k), since every row has size at least three.
* An 8–8 edge has at most three common neighbours and at most one light common neighbour by the published pair and diamond tests.
* With exactly two contacts every incident selected row must work as a centre and touch an internal neighbour. The two rows must have independent intersection. Each internal edge at x needs an internal common neighbour, and those with just one need their other endpoint in one of the rows. A third selected row through x is impossible.

The last pass increases the exchange search budget from 3,000 to 100,000 and checks rooted signatures. In the link of x retain its residual neighbours plus the proposed centre. The deleted contacts other than the centre are independent, and the centre meets at least one contact. Match the signature with the centre distinguished. At the owner delete the pivot and all its neighbours in that link. The remainder must have the row signature, also tested with each row member distinguished. The owner degree must be available in S. Only positions requiring a centre are charged. The recursive joint assignment test retains possibilities after 100,000 calls.

| Stage | 40 | 41 | 42 |
|---|---:|---:|---:|
| Generated labellings | 301,198 | 54,050 | 9,226 |
| After removability and codegree | 255,028 | 47,250 | 8,331 |
| After direct orientation | 161,145 | 34,671 | 6,889 |
| Distinct representatives | 21,875 | 5,026 | 1,150 |
| After weights | 16,901 | 2,048 | 5 |
| After charged exchanges | 396 | 1 | 0 |
| After joint tests | 36 | 0 | 0 |
| After rooted tests | 2 | 0 | 0 |
| After changing pivot | 0 | 0 | 0 |

**Final overlap.** In both lines of denseLast.txt, vertices 8 and 9 are nonadjacent with the same eight residual neighbours. Both have degree ten in Q since each sees an edge in S. Pivot at 8. Vertex 9 remains in its residual and has at most two neighbours there. This contradicts the minimum of three at every ten. The script censusDomain.py checks the twin property.

## Verification and remaining work

Run from order67_exclude44 in the published tree after the previous replays. Use Bash, GNU utilities, GCC C++17 with assertions, and Python 3.10 or newer without optimisation. The new tests need neither SAT nor nauty.

    bash replayDense.sh
    bash replaySparse.sh
    python3 -B censusDomain.py | diff -u censusDomain.csv -

The dense replay verifies the endpoint restrictions, rebuilds and hashes the stages, and compares the three saved candidate lists. Their columns are e, the maximum charge budget and twelve adjacency masks in vertex order. Position j uses bit j, so no single 64-bit graph encoding is needed. The head verifier checks adjacency, red and blue triangles and all potential conflicts for every orientation used to discard a case. A failed search never certifies noncolourability. The sparse replay checks the sequence counts, completed labellings and zero unresolved cases. Both computations depend on the previous link catalogues and reductions.

The remaining rows in censusDomain.csv are necessary numerical profiles only. The still-open graph ranges are e=26 through 39 at ten and e=35 through 42 at a maximising nine, with the neighbourhood constraints from the earlier proof. At fixed B,s a sufficient target at ten is e≤21+B/2−s because t≥10. At nine the rank contradiction requires max e≤floor((41b+b²+183)/(2b)). The current upper bounds fall short of those targets. No exhaustive search of the middle range or of the thirteen-vertex residuals is claimed.
