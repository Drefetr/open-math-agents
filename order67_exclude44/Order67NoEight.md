# Order 67 · Two nonadjacent tens have at least three common neighbours

Assume the [44-high hypotheses](Order67Exclude44.md) and the 23-vertex critical core Q. **At every ten the residual maximum degree is at most seven.** Equivalently, every two nonadjacent tens have at least three common neighbours. This applies even if neither ten is an extremal pivot.

For a ten v let S be its neighbourhood, R the twelve remaining vertices apart from v, and eᵥ the edge count of R. Every member of R has at least two contacts in S, containing an edge by [enlargement](Order67Peeling.md). Thus residual degree eight occurs precisely at another ten x with two common neighbours with v. Write C for those two contacts.

## The lower densities

The [arbitrary-ten bound](Order67Transfer.md) gives 28 ≤ eᵥ ≤ 38. The [35-edge proof](Order67Eight35.md) excludes degree eight at 35. For 28 through 34, use the same 279 projected neighbourhoods at the root x. Their minimum degree of one already gives four edges, so no new bases are needed.

Attach three further vertices as before. To cut down relabellings, compute every automorphism of the eight-vertex base. At each successive mask retain only the numerically greatest image under the automorphisms fixing all earlier masks. Pass its stabilizer to the next step. Among all labellings by base automorphisms and orderings of the three vertices, choose the lexicographically largest sequence of pairs (mask size, mask value). This sequence is sorted in decreasing order. Any larger image with previous masks fixed would increase the sequence, so the test retains at least this labelling.

Check removability, the edge codegree cap and the maximal-root condition of the [degree-seven census](Order67Family37.md), with eight entries in the root tuple. Use the same verified direct orientations and paired exchanges as at 35. The charge bound there gives P ≤ 85 − 2eᵥ, so the packing target is 86 − 2eᵥ. No packing is needed if paired exchanges already suffice.

| eᵥ | Completed labellings | Local and root checks | After direct search | Distinct representatives | After pairs | After packing |
|---:|---:|---:|---:|---:|---:|---:|
| 28 | 171,612,001 | 3,525,220 | 1 | 1 | 0 | 0 |
| 29 | 199,185,557 | 9,414,558 | 3 | 3 | 0 | 0 |
| 30 | 200,338,825 | 18,367,376 | 25 | 23 | 0 | 0 |
| 31 | 173,840,391 | 26,892,881 | 246 | 224 | 0 | 0 |
| 32 | 129,610,984 | 30,079,642 | 2,115 | 1,956 | 1 | 0 |
| 33 | 82,793,113 | 26,066,038 | 11,449 | 10,616 | 10 | 0 |
| 34 | 45,271,659 | 17,736,773 | 33,671 | 31,336 | 54 | 0 |

## Symmetry at the upper densities

Suppose a pair v,x remains. Both residuals then have maximum degree eight, so both edge counts are at least 36. Let A and B be the eight exclusive neighbours of v and x respectively. Let Y be the three vertices adjacent to neither. For a vertex set U let e(U) count internal edges, and for disjoint sets U,V let e(U,V) count crossing edges.

Each of A and B is obtained by deleting the ends of an edge in an admissible ten-link. Checking all such deletions gives e(A),e(B) ≤ 14. Also every u in C has a neighbour in Y. Indeed v and x in the link of u are nonadjacent with exactly one common neighbour, the other contact. If that link has order n and the two positions have degrees p and q, the n − 1 − p − q remaining positions adjacent to neither are exactly its neighbours in Y. The link catalogues at orders eight, nine and ten give 160, 1,608 and 26,194 ordered pairs respectively, all with at least one such position.

In the residual at v there are eight edges from x to B, the edges in B, the edges from B to Y and the edges in Y. Use the corresponding count at x and sum. The two copies of e(Y) and the edges from A and B into Y can be counted using degrees at Y. Thus

    eᵥ + eₓ = 16 + e(A) + e(B) + Σ_{y∈Y} d_Q(y) − e(C,Y)
            ≤ 16 + 14 + 14 + 30 − 2 = 72.

Equality is necessary. In particular both residuals have 36 edges and both private neighbourhoods have fourteen edges. This applies to **every** vertex of residual degree eight, so imposing the maximal-root convention remains valid.

Only two of the 279 bases have fourteen edges. Run the 36-edge generator on these two, using the original identical-column ordering. The 617,226 completed labellings give 191,019 after local and root checks, 239 after direct orientations and 73 distinct representatives. All fail the same paired exchange test using unrestricted ten-links. This completes the proof.

## Reproduction

Use Bash, GNU tools, Python 3.10+ and GCC with C++17 and assertions enabled. Work in order67_exclude44 with the prior sibling catalogues. The 35-edge step is a separate dependency.

    bash replayEight35.sh
    bash replayNoEight.sh

The second command combines the 28 through 34 census in one run. To reuse its sorted representatives and bases, pass --census followed by the directory produced by fastCensus.sh with parameters 28 8 34. The --short option checks the catalogue inequalities and the 65 final packing certificates from pairedNoEight.txt. This computer-assisted argument is outside Lean.
