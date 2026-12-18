# Closing the two-sign intersection

This updates [Pair33](Pair33.md) with the [transition results](../simultaneous_selection/transition/README.md) from 8c98f7f91f912baa73310b9652a2a82e3fada896. The subsequent [omission audit](Omission.md) supersedes the six-state intermediate result and is applied to all current output files. At **original H=33**, the [origin list](../simultaneous_selection/transition/Original3.csv) now leaves **141** triples after [normalisation](TwoEnds.md), with X₀≥41. In particular all witnesses span A and 26≤a≤32. Before omission, **reduced H=33** requires 34 active vertices, all highs pure, E=e=18, and 18≤D≤23.

## Reproduction

From the integration directory use [Complete.sh](Complete.sh) as in [Terminal](Terminal.md). The terminal manifest pins the consumed transition inputs. The --all mode runs Layer.py, Complete.py, Bridge.py, Omit.py and Normal.py after the earlier components. Both uncached modes reconstruct the 12,172-row Pre.csv from the baseline detailed data using Scope.py and Extract.py. The --cached mode uses the hashed extract. Run `python3 -B BridgeJoin.py` separately to check the shared-support step. It reads the unchanged paired and earlier joint catalogues. All script options named --write are for regeneration in the integration directory only when used with the integration scripts.

## The six reduced cases before omission

[Layer](../simultaneous_selection/transition/Layer.md) eliminates 110 further original triples and proves D₀−e₀≤9. [Complete](../simultaneous_selection/transition/Complete.md) combines local slack with summed deletion and width prices. It applies to a completed graph with 33 highs itself. Its width W is 1362, 1366 or 1370. At D≥22 the Layer cap is at most 1368, so only the first two widths remain.

The terminal search imposes these restrictions on the actual reduced population. Set τ=Σ_high(9−b)₊. From the active degree sum and the pure high contribution,

    W = 1224 − 2D + 2X − 2τ.

At D≤21 use τ≥X−D−73. At larger D use τ≥X−D−71. In either case τ≤X−D−69 and τ≤3(33−P). It must have parity X−D−1. Use the smallest such nonnegative τ. Increasing it can only hurt the remaining width and selection scores and the light bare capacity. Charge the additional τ above the original parity loss at 2 units of width, 58 of score and one unit of capacity each. At a minimum-X representative τ=0 in all six cases. No feasibility between endpoints is implied.

| D | 18 | 19 | 20 | 21 | 22 | 23 |
|---|---:|---:|---:|---:|---:|---:|
| Minimum X | 87 | 88 | 89 | 90 | 91 | 92 |
| Maximum X | 94 | 95 | 94 | 94 | 93 | 93 |

In particular X≤68+D would be a sufficient upper bound on this stratum. R is one minimal witness here. Indeed each witness spans A, hence has even excess strictly greater than 34/2. Its excess is bounded by E=18, leaving no additional edges in R. Also e=E leaves no further internal marked edges.

## Shared marked support and original edits

For the [minimum-positive signing and its reversal](../simultaneous_selection/transition/Bridge.md) keep n=r+m fixed, where m is the number of mixed **high vertices** in this directory. In Bridge the letter m denotes the crossing count c. Always c≤c₀≤9, so n≤2 in both completions. In fact this support bound holds for any complete signing of these origins by monotonicity and SmallCut. Thus all their completed successors satisfy X≥79+3r+m by Pair33. The old exceptional triangle at id 381 is excluded by Layer.

[BridgeJoin.py](BridgeJoin.py) intersects the two signed sides of [Pairs33.csv.gz](Pairs33.csv.gz) with the same origin id, critical excess, induced excess, original and final crossing counts and n. It retains the mask of each side at its actual active degree slack u. Each side has a range of internal bare counts z from the active boundary equation and the ambient cap. The common original count z₀ and the two positive edit counts are joined before projecting. Explicitly let i=(e₀−e)/2, δ=c₀−c. For p internal and q crossing positive edits on one side, use i−p and δ−q on the other. If i>0, both signs must occur among these edits, since every triangle using an internal edge has only internal or crossing edges. With G=D₀−D, insertions account for z−z₀−p internal edges and G−2(z−z₀)−q crossings. Require G≥2p+q and intersect the resulting z₀ intervals on both sides. As in Bridge, a sign gaining at least half the active incidences must also occur in the earlier favourable route table.

Restrict the [promotion calculation](../simultaneous_selection/transition/Promote.md) on the minimum-positive side to the same n. Keep only original defect totals large enough to cover a possible reverse defect. For each assignment of exterior marked degrees, combine its local table with that of the remaining pure original inactive lows. The two separate score maxima give upper bounds on the credit. Take their minimum including the chord adjustment within each such choice, then maximise. The resulting threshold is a lower bound on X of the minimum-positive side. The reverse side has its own lower bound. This join still relaxes the edited incidences at individual vertices and can combine separate optima within the promotion table.

[Transport.csv.gz](Transport.csv.gz) stores 175,823 tuples of projected data. Its fields include the original id, minimum-positive completed record, common cuts and support, two positive edit counts, pre-completion signed debt, reverse H and D, the common z₀ interval and both X floors. Both record lengths are one. The two X floors are lower bounds, without a joint attainment claim. All surviving transports have H≥34 on both sides. The transport uses the outer X ceilings from JointProof.

[Transport.csv](Transport.csv) counts the minimum-positive and reverse projections separately. On the first side the join reduces 2,887 parent links to **2,886**, and 681 records with a specified crossing count to **680**. It retains 225 states in 37 groups and 360 records without the cut. Four original IDs 229,278,328,378 account for every possibility with n=2. They require 28≤a≤31, E=e=e₀=16, D=D₀=25 and c=c₀=9. By SmallCut the two exterior vertices then have marked degrees five and six and are adjacent. Every one of the 141 origins still has a zero-cut route. A proof excluding all positive cuts alone would therefore leave all these origins open in this projection.
