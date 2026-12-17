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
