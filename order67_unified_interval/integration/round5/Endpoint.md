# Endpoint audit at reduced H = 42

This note verifies the existing endpoint and exterior filters on the completed, reduced, noncolourable order-67 branch. Assume the historical K₄-free host, maximum degree thirteen, no safe fourteen, retained ambient bare labels and the reduction, comparison and restoration inputs in the [round-four ledger](../round4/Dependencies.md). The active set A has 25 vertices, minimum internal marked degree eight and all 42 exterior vertices are high. The conclusions here do not transfer to an original host or to an exterior containing an inactive low.

## Why excess 18 is forced

By the [single-witness floor](Floor.md), every edge-minimal noncolourable witness spans A and has at least 109 marked edges. The [111 exclusion](../round4/Graph111.md) bounds the induced number above by 110. At 110 the three ambient bare-count proofs concern **induced** excess 20 for all allowed union excesses. In particular they cover a smaller witness inside 110 induced edges. [Join110.py](../../path_boundary/Join110.py) checks the original eight-field keys and masks at each step.

| Cumulative 110 filter on the comparison data | Histograms | Histogram/X pairs |
|---|---:|---:|
| [Input](../../hall/edge110/Survivors.csv) | 588 | 16,119 |
| [B = 4](../../hall/edge110/round4/four_bare/README.md) | 387 | 10,254 |
| [Pure B ≤ 2](../../hall/edge110/round4/pure/README.md) | 372 | 9,588 |
| [B = 3](../../hall/edge110/round4/three_bare/README.md) | 0 | 0 |

The [three-bare proof](../../hall/edge110/round4/three_bare/README.md) has a route independent of its optional mixed-graph prices. The first triangle-free weight pass uses the safe five through eight floors 5, 11, 14, 17 and the strict large-set condition of [Five](../../hall/edge110/round4/three_bare/Five.md). At deficit seven, any two threes and all positive deficits fit in a tight eight whenever there are at most six lower weights. A set of order at least ten then has at least four threes. Distinct bare contacts on each such eight ensure the corresponding triples are disjoint and miss all retained exterior labels. Of six pairs at least one has no intervening bare edge, so removing those two labels restores six safe positions. The strengthened test is used only when the neighbours already certify enough threes.

All five output profiles have clipped total 99, no zeros and no entry above three. Since the cut is 99−u, this excludes 138 rows by positive shortfall. Another 231 rows have marked demand greater than three times the mixed count, impossible. In the remaining three pure rows, an independent five of cost five would consist of ones and dominate the other 37 vertices by the six floor. The five have total capacity 60, forcing at least 14 outside vertices with just one neighbour in the five. Two sharing their sole neighbour give an independent six of cost at most ten. Raising this independent five floor to six leaves 27 twos and 15 threes.

If three twos share a centre, they are independent by bareness. In the cheap subgraph each of the three has degree at most seven and at most five private neighbours, since an independent cheap eight costs only sixteen. Their neighbourhood union therefore has size at most (21+15)/2 = 18. At least six further cheap vertices miss all three and supply an independent triple. This gives six with cost twelve reaching at most ten actives, contradicting [PureSix](../../hall/edge110/round4/three_bare/PureSix.md), which permits mixed exteriors. The 27 twos consequently need 54 slots against at most 50. The script checks this proof partition independently of the ordering of rejection codes.

The 372 rows include three already removed by the later round-four prices. Only **369 rows and 9,504 pairs** remained live at e = 20 in that snapshot. The 110 proof cannot remove another copy of a previously lost row. Now Q is contained in the critical union, which is contained in the induced marked graph. Both bounds force equality of these edge sets, giving E = e = 18. This is the scope of [Endpoint42](../../path_boundary/Endpoint42.md). Older open-case descriptions in critical transfer are superseded here.

## Verification of the published 109 filter

[Endpoint.sh](Endpoint.sh) regenerates [Cuts.csv](../../hall/edge109/Cuts.csv) and [PureFive.csv](../../hall/edge109/PureFive.csv) byte for byte. It runs the existing prescribed-path test on the 6,591 seeds with pinned digest. The 5,553 multiple-light and 568 boundary rejections leave 470 seeds. Those are link rows, not projected histogram deletions.

The [exchange](../../hall/edge109/Exchange.md) uses internal degree counting both labels. The private-group cap at eight anchors and order sixteen is the weaker 40. At a marked singleton partner the special anchor split preserves independence in each part. In the five-cycle case at least three miss the partner, and both the chosen pair among these and a pair among the other three can be independent. The gain 72 is verified for the listed splits and all possible base sizes. Payments use the full capacity 13−d even at a deficient centre. At a degree-five mixed high with four marked contacts and exactly one other mixed high the induced path ends give two unpaid incidences, each worth at least six. The sole-mixed odd-cycle charge applies only with one mixed high. The reserve for fifteen positions of weight at least three is used only for B ≤ 4 by [Restore](../../hall/edge110/round4/four_bare/Restore.md).

For a second check on the arithmetic, reuse the verified local charge table. Process mixed degrees p in descending order and try every exterior marked count q from 0 to min(p,m−1). The active marked count is j = p−q and total contacts range from j to 13−q. Minimise the signed adjustment separately for each baseline and each exact accumulated j, then select the required total D−18−u. Positions with equal accumulated count have the same available suffix. This forward calculation has no unreachable-state sentinel. Every one of the 2,782 gaps agrees exactly, including the separate unscaled pure costs.

| Input | Before rows | After rows | Before pairs | After pairs | D values before and after |
|---|---:|---:|---:|---:|---:|
| v3 | 2,782 | 2,066 | 60,968 | 44,626 | 38 |
| Round four | 1,451 | 1,160 | 34,023 | 27,052 | 37 |

The last row intersects the two masks on their common v3 input. The remaining counts at B = 0 through 5 are 55, 184, 59, 614, 247, 1. The unique five-bare key in order (E,e,D,aa,u,m5,m6,m7) is (18,18,18,5,0,0,0,0). It retains exactly (1 shifted by 138) minus (1 shifted by 85), or 53 bits verified by equality. This row passes a necessary test. No new search on the nine witness populations or on the five-bare case is made here.

## Reproduction and scope

Run `bash Endpoint.sh /absolute/scratch` from this directory. A second argument may supply the absolute seed path produced by Floor.sh. Append `--full` to rerun the published three-bare graph searches, including their corrected historical suffix tests, on a temporary copy. The quick path accepts the published restoration censuses and regenerates both weight passes. The earlier four-bare and small-bare proofs and the 111 exclusion are inherited from the round-four audit. These graph and integer arguments are outside Lean.

| Input | Revision |
|---|---|
| Original 110 profiles | `124095dc99a4bf61074b1d602e31d0ffe993d799` |
| Four bare | `c3e065518a4cc107907596756c83ef8a1992e30f` |
| Small-bare pure | `14de817512bec80fc67953600e0d25a2ed8711eb` |
| Three bare | `da75556890b7bf1933168f7baf8892a980356746` |
| Endpoint proof and join | `2fd34a70901242305b4b705a00f63db243b2f218` |
| Existing 109 audit | `bc89de401890c77589afc99631922513427e2ba7` |
| Published round-four masks | `848f9800a1fa1c27220cb5d95247f2fd06714628` |
