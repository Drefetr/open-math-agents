# Order 67 · Excluding residual degree eight at 35 edges

Under the [44-high hypotheses](Order67Exclude44.md), let v be **any ten** of the 23-vertex critical core Q. Let S be its ten neighbours and let R be the other twelve vertices besides v. Denote the edge count of R by e.

**If e = 35, then the maximum degree in R is exactly seven.** The [degree-six exclusion](Order67Near35.md) supplies the lower bound. No choice of extremal pivot is needed for this result.

## A charge bound at a high residual degree

Give each vertex the weight of its Q-degree minus eight. Write P for the sum of the sizes of the ten S rows into R minus 30. Counting incidences in R gives

    w(R) = 2e + 30 + P − 96 = 2e − 66 + P.

For every x in R of residual degree d at least seven, its weight k is at least one by the two-contact lower bound. Its neighbours have total weight at most eleven by the [neighbouring weight bound](Order67Exclude44.md), and its 11 − d nonneighbours in R other than itself weigh at most two each. Hence

    P ≤ 99 + k − 2(d + e).

At e = 35 the presence of a residual degree-eight vertex x forces k = 2 and **P ≤ 15**. At degree seven a nine gives P ≤ 16 and a ten gives P ≤ 17. The latter two bounds are not needed here.

## Proof at degree eight

Use the [degree-eight census](Order67Balance36.md) with the target reduced by one. The same 279 bases suffice. Indeed x has exactly two contacts u,w, and they are adjacent. Each neighbour of x in R has at least two common neighbours with x in Q, of which at most one can be a contact by K₄-freeness. Thus the eight internal neighbours induce minimum degree at least one and at least four edges. This covers the four-edge threshold used to generate the bases at 36.

For every vertex of residual degree eight apply the [paired contact test](Order67Paired36.md). Allow all admissible ten-links at v and x with maximum degree at most five, all weights for both owners subject to the endpoint tests at v, and row sizes three through seven. Omit the 36-specific restrictions on contact weight and the link size at x. Try the two exchanges on a single consistent pair of rows. The direct search and both exchange searches use a 2,000-node budget. Every successful orientation is checked by the original verifier in heads.hpp. Failure or exhaustion retains the possibility.

| Test | Count |
|---|---:|
| Completed labellings | 33,615,964 |
| Local checks and root ordering | 15,723,321 |
| After direct orientation | 113,761 |
| Distinct representatives | 60,225 |
| After paired exchanges | 249 |
| After verified packing | 0 |

The [orientation packing argument](Order67Finish36.md) with target sixteen now applies to every remaining representative, since P ≤ 15. The independent verifier reconstructs all conflicts and checks the capacity on every triangle-free mask of size three through seven. No numerical profile table or later weight search is required.

## Replay

Use Bash, GNU tools, Python 3.10+ and GCC with C++17 and assertions enabled, in order67_exclude44 beside the earlier proof directories.

    bash replayEight35.sh
    bash replayEight35.sh --short

The second command starts at pairedEight35.txt and checks the final packing. The first also rebuilds and checks the four hashes in eight35.sha256. JOBS controls parallelism and defaults to four. This is a computer-assisted argument outside Lean.
