# Transfer to 34 original highs

Assume the historical noncolourable order-67 hypotheses with **34 original
highs**. Complete only among these highs. This adds bare edges and does
not change the marked graph, active support A, low bare degrees, critical
union excess E, induced excess e₀ or active debt D₀. No hypothesis about
the number of promotions is used. These cuts apply before either sign
and are independent of the reduced 34-high catalogue.

Use the embedded order bound of [RoundTwo](../../critical_transfer/RoundTwo.md),
the strict density input of [Restart](../transition/Restart.md), and
[No14](../transition/No14.md) on individual witnesses. Thus
25 ≤ a ≤ 33, 16 ≤ E ≤ e₀ ≤ D₀ ≤ 5a and a < 2e₀. In particular the
bound on e₀ concerns all induced marked edges, including edges outside
the critical union. Every active vertex has at least eight internal marked
neighbours. No assertion that every witness spans A is required.

Apply [Coverage](../../inactive_recurrence/Coverage.md), dropping the
nonnegative slack and crossing terms in (1) there. The exterior admits
a good colouring since every witness is on A. This gives even upper
bounds on e₀ plus twice the number of internal bare edges, in order from
a = 25 to a = 33,

    30, 34, 40, 46, 50, 56, 62, 68, 72.

**The original H₀ = 34 branch requires e₀ ≤ 44 and D₀ ≤ 47.**
There are 18,761 initial triples and 1,880 surviving this price screen.

| Pass | Triples left | Maximum e₀ | Maximum D₀ |
|---|---:|---:|---:|
| host | 2,872 | 52 | 55 |
| next | 1,929 | 46 | 49 |
| final | 1,880 | 44 | 47 |

## Common columns

Rebuild [Upper33.columns](../upper/Upper33.py) with H = 34, L = 33
and the full weighted deletion table for excess 16 through 72.
The [contact and weighted proofs](../upper/Upper33.md) use the high and
low counts parametrically. The upper bound 34 on live order in that
argument suffices here because the initial support already has at most
33 vertices. During a deletion all disappearing positions are removed
from the live set. Every surviving witness is still a witness in the
original marked graph. Use the weighted comparison as a necessary row.

Include both clipping inequalities of [Upper40](../upper/Upper40.md).
Its only use of 34 in the clipping calculation is as an upper bound on
the number of active positions. Keeping that bound is safe here. Use
the raw pure-thirteen inequality of [Order24](../transition/Order24.md),
including its low-neighbour correction. This is the direct ambient
[AnchorDemand](../../pure_neighbourhoods/AnchorDemand.md) estimate. In
particular it does not require 33 highs. The row `aa` enforces the
Coverage bound above using the sum of bare degrees into A on A.

## Three passes

First use these columns alone. In each pass test two integer prices,
obtained by targeting e₀ and D₀. The checker uses objective zero for
both since each target is constant at a fixed cut. Apply the exact
[Residual.compute](../upper/Residual.py) rule of [Order31](Order31.md)
with positive rounding allowances at scale 10⁸. Discard a cut only
on a strict negative corrected numerator.

For the second pass the preceding cuts certify e₀ ≤ 52. Add the
summed high-root inequality of
[Upper32, Section 2](../../../order67_lower33/Upper32.md), counting
**34** roots. For each high delete its closed neighbourhood. With l
neighbours in A, the surviving induced live excess is bounded by

    52 − (0,8,14,18,22)[min(l,4)].

For an upper bound through 46 use the original deletion counts of
Upper32. For a larger bound allow **three** further deletions.
Indeed one live deletion drops excess by at least eight if a witness
survives, leaving at most 44. The old two-deletion argument now applies.
Each live deletion removes at least 16 width units by the eight live
marked incidences. Thus take the minimum of 4T₁₂(66−d−i)+16i for
0 ≤ i ≤ 3 in the latter case. The script corrects the two-deletion
coefficient before evaluating any price. The third pass, after checking
e₀ ≤ 46, uses the unmodified summed high-root rule at that cap.

## Transfer and replay

Run with assertions and g++ from `order67_unified_interval`.

```sh
python3 -B simultaneous_selection/round5/Original34.py
```

In [Original34.csv](Original34.csv) join on (H₀,a,e₀). Bit d of each
mask represents D₀ = d. The input mask contains the whole preliminary
interval e₀ through 5a. The six rejection columns identify the first
strict price in [Original34.json](Original34.json). They and the retained
mask partition the input. A rejected bit removes every refinement at
that original triple. A retained bit is only a necessary condition.
This is a separate screen and does not include the independent PathRank
cut. No new step is Lean formalized. The input revision is
`96ac27ea986b23e75eeb0a1afb66978af37bc26c`. Additional SHA-256 pins are

```text
0f3c5580c193dd4a6e1c0dbb3589108d96c9718220aada59d1a564494b38464c  simultaneous_selection/upper/Upper33.py
8593e60b81ade493b8ae804b146df613d6febee30cdd732454b275d34bcc5cdb  simultaneous_selection/upper/Upper40.py
885e8b3ab824f943c717b1f7dd7ee9738c4d4bb9db8576d3dad10eea23f3d2bf  inactive_recurrence/coverage.csv
```
