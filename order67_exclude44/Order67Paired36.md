# Order 67 · Paired exchanges at 36 edges

Assume the hypotheses of [the preceding reduction](Order67Balance36.md). In the 23-vertex critical core Q give each vertex weight equal to degree minus eight. Choose a ten v maximising neighbouring weight s, breaking ties by minimum residual edge count e. Write S for its neighbourhood and R for its twelve nonneighbours. Let t be the edge count in S. Throughout this note e = 36.

**The maximum residual degree cannot be eight.** The six-regular case was already excluded. Thus the maximum degree in R is seven.

## Testing the same two contacts in four links

Let x in R have exactly two contacts in S, denoted u and w. They are adjacent by the enlargement argument. Put B = N_R(x) and Y = R minus x and B. In the degree-eight branch x is a ten, |B| = 8 and |Y| = 3. The same construction works for a nine with residual degree seven and four vertices in Y.

1. In the link at x, delete an edge marking u and w. Match the remainder to B by an induced isomorphism. Use neighbour-degree signatures to index candidates, then check adjacency and nonadjacency explicitly. Keep the two masks on B together. They are disjoint by K₄-freeness. Interchanging their names is harmless since the two orders at v are both available.
2. Extend the masks by arbitrary subsets I and J of Y, and include x in both. These are the rows Mᵤ and M𝓌 in R. Both must be triangle-free. The intersection I ∩ J must be independent. The codegree of uw is exactly 2 + |I ∩ J|. Its common neighbours are v, x and this intersection. A third vertex in S would give a triangle in the link of v.
3. In the link at u, the nonadjacent positions v and x have exactly one common neighbour w. Delete v and all its neighbours in that link. The remainder is precisely Mᵤ with x distinguished. Match the rooted signature, the owner weight and the degree of w in that link, which equals the codegree of uw. Do the same at w. For an owner of weight k the degree in S must be 7 + k − |M|. Require both resulting degrees and weights on a single edge of an admissible link at v. Signature collisions can only introduce extra candidates.
4. Both contacts are exchange centres. At a marked deletion, neither exchanged neighbourhood can be removable. Apply the direct orientation check to each replacement on the same row pair. If either orientation succeeds the pair fails. A search timeout keeps that possibility. A genuine completion must provide a pair at each applicable x, although the test permits different completions at different x.

The Python tables list pivot edge types, rooted owner signatures and two-contact projections at x. The C++ matcher tries every induced embedding after the signature lookup. The row tests use the same deletion signatures and verified head rule as [the transfer proof](Order67Transfer.md).

## Degree eight

By [the 36-edge boundary argument](Order67Family37.md) only t = 20 remains. Use both twenty-edge links. A degree-five position is heavy, and at degree four the rooted endpoint test can force a heavy position as well. Every row has size at most six since the two links have minimum degree at least three.

Write h for the total weight of the two contacts. The weight of R is 6 + s. The weight of B is at least s − 2, because x weighs two and Y has capacity six. Thus h ≤ 2. If h = 2 then x ties v in neighbouring weight and its link has twenty edges. If h = 0, the common light edge argument in the preceding proof gives at most sixteen edges in the link at x. These tests leave 24 ordered pivot types, 419 owner records and 11,203 labelled contact projections before matching to R.

| Stage | Representatives remaining |
|---|---:|
| Previous degree-eight census after canonicalisation | 1,447,132 |
| Three direct orders, 5,000 nodes each | 175,320 |
| Paired exchanges, 12,000 nodes | 84 |
| Paired exchanges, 250,000 nodes | 78 |
| Direct check, 1,000,000 nodes | 73 |
| Weight assignment | 70 |
| Local exchanges | 11 |
| Joint centres and owner types | 1 |
| Simultaneous contact embeddings | **0** |

The paired test alone is independent of the previous profile count. For the later stages use all 141 maximum-s profiles with t = 20 in domain37.csv, prior to the previous degree screens. This includes all 117 profiles left for degree eight. Apply the existing joint tests with 100,000 exchange nodes. The last representative in last8.txt fails when the selected contacts at each two- or three-contact position must fit a single link. The argument is computer-assisted and has no new Lean formalisation.

### Reproduction

Run in order67_exclude44 with the earlier catalogues and sibling proof directories, GCC C++17 with assertions enabled, Bash, GNU utilities and Python 3.10+. The full replay regenerates the degree-eight branch. The short replay starts at candidates8.txt, the 84 graphs remaining after the first paired pass.

    bash replay8.sh
    bash replay8.sh --short

generation8.sha256 and proof8.sha256 bind the stages. A raw record contains e followed by twelve adjacency masks. The weight and joint records insert the charge cap after e. All counts are necessary-test survivors. The target of excluding exactly 44 highs remains open.

## A necessary ten at residual degree seven

**Some degree-seven vertex of R has degree ten in Q.** In particular, a search may root at such a vertex. The earlier largest-tuple root convention for the entire degree-seven census does not guarantee that its chosen root is a ten. To change the root, relabel the candidates or restrict that comparison to the eligible vertices.

Suppose instead every vertex of residual degree seven is a nine. These are the only other possible degrees in Q since each vertex needs two contacts. Apply the preceding paired test at every such position. Here |B| = 7, |Y| = 4. Use the order-nine link catalogue at x. At v take all ten-links with 16 through 20 edges, the full range at this stage, requiring a heavy position at degree five. Allow rows of size seven. The restrictions specific to two tens on h and the size of the link at x are disabled.

| Stage | Remaining |
|---|---:|
| Degree-seven representatives from the complete census | 1,313,455 |
| Three direct orders | 232,084 |
| Paired exchanges, 5,000 nodes | 5,876 |
| Paired exchanges, 100,000 nodes | 688 |
| Direct check, 1,000,000 nodes | 658 |
| Weight test, requiring nines at residual degree seven | 658 |
| Local exchanges | 566 |
| Joint centres and owners | 130 |
| Contact embeddings and whole-contact support | 9 |
| Integer conflict certificates | **0** |

This computation uses all 336 maximum-s profiles in domain37.csv. The weight test in denseWeights.cpp restricts residual degree seven to weight one before calculating any lower weights. For the last joint pass, generalise the [whole-contact support test](Order67Balance36.md) to every vertex with two or three contacts, determined by 8 + wᵢ − dᵢ. The previous regular proof used wᵢ < 2, which is equivalent only under regularity. Degrees with more contacts retain the general row and owner restrictions.

For the last nine representatives the following integer certificates use the same clause construction as the six-regular proof. In a row of size m at most K(m − 3) weight can be covered. Summing over rows forces total weight ≤ KP, while the maximum P in the input is 10. The indices follow paired7.txt.

| Graph | Distinct clauses | Weighted clauses | Total weight | K |
|---:|---:|---:|---:|---:|
| 1 | 30,804 | 45 | 11,000,003 | 1,000,001 |
| 2 | 21,465 | 26 | 10,200,000 | 1,000,000 |
| 3 | 5,154 | 40 | 11,000,001 | 1,000,001 |
| 4 | 56,097 | 47 | 11,728,890 | 1,000,001 |
| 5 | 39,994 | 54 | 12,464,272 | 1,000,001 |
| 6 | 32,749 | 59 | 12,061,564 | 1,000,001 |
| 7 | 3,964 | 31 | 11,000,000 | 1,000,000 |
| 8 | 12,616 | 57 | 12,188,549 | 1,000,001 |
| 9 | 56,462 | 60 | 13,762,822 | 1,000,001 |

A linear programme suggested clause weights. The proof needs only the saved integers. verifyCost36.cpp recomputes the clauses from verified orientations, sums each selected clause at most once per possible row, and checks the strict contradiction with 10K for each graph.

## Consequences for the remaining profiles

Choose the now-required ten x with residual degree seven. Let C be its three contacts in S and Y its four nonneighbours in R other than x. The latter vertices are nonadjacent to both v and x. Let w denote total weight on a set. Counting the weight of the seven neighbours in R gives

    w(R) = 46 + s − 2t,
    sₓ = s + 44 − 2t − w(Y) + w(C).

As sₓ ≤ s, we obtain **w(Y) ≥ 44 − 2t + w(C)**. If R has y nines and z tens including x, then z ≥ 1 and w(Y) ≤ 2q + min(4 − q,y), where q = min(4,z − 1). This argument depends only on the populations. It removes 127 of the 334 surviving maximum-weight profiles from domain36.csv.

| t | Before | Eliminated | Remaining | Required w(Y) − w(C) |
|---:|---:|---:|---:|---:|
| 16 | 6 | 6 | 0 | ≥12 |
| 17 | 25 | 25 | 0 | ≥10 |
| 18 | 62 | 44 | 18 | ≥8 |
| 19 | 102 | 37 | 65 | ≥6 |
| 20 | 139 | 15 | 124 | ≥4 |

At t = 18 all four vertices of Y are tens, all three contacts are light, and sₓ = s. The link at x has at least 18 edges by the tie rule. This leaves a particularly restricted family for the next search.

domainPaired36.py also checks that the implied population of neighbours of x, its weight and a possible link size occur in the arbitrary-ten table with the tie order respected. This last check removes no further profiles. There are 207 maximum-s profiles at 36, and 8,062 across all residual sizes. These are necessary conditions only. The other pivot choices, including arbitrary tens at 37 and 38, are unchanged.

## Replaying the second exclusion

The full run starts at the degree-seven bases. The short run starts at the 5,876 graphs in candidates7.txt. The certificate-only run checks paired7.txt without repeating the earlier filters. The file selected7.txt contains the 130 graphs just before contact embeddings. The first two commands require the same prior catalogues as the degree-eight replay.

    bash replay7.sh
    bash replay7.sh --short
    bash replay7.sh --certificates
    python3 -B domainPaired36.py | cmp domainPaired36.csv -

The full degree-eight replay was run from scratch. For degree seven the existing full census was checked against its saved hash, followed by the new tests in stages and the short replay. These are local computer-assisted results. The degree-seven family containing at least one ten at degree seven and the maximum-core-degree-nine branch remain open.
