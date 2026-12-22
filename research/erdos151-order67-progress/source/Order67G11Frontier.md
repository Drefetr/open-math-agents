# Order 67 beyond twenty-five highs

A vertex is **high** if at least six incident edges belong to no triangle. It is **heavy** if at least eleven do. Write `b(v)` for the number of these bare edges, `d(v)` for the ordinary degree, `H` for the high count and `X` for the heavy count.

The graph in each statement is a K₄-free simple graph on 67 vertices. Every row gives both a safe set of size at least fourteen and a clique transversal of size at most 53. The [unconditional bound through 25](Order67G11TwentyFive.md) needs no local assumption. The extensions here have the indicated extra hypotheses.

| High count | Extra hypothesis | Source |
|---|---|---|
| H ≤ 26 | X ≤ 1 | [One heavy vertex](Order67G11Frontier.lean) |
| H ≤ 26 | X ≤ 2 | [Two heavy vertices](Order67G11Double.lean) |
| H ≤ 26 | X ≤ 4 | [Four heavy vertices](Order67G11Quad.lean) |
| H ≤ 26 | X ≤ 5 | [Five heavy vertices](Order67G11Quint.lean) |
| H ≤ 26 | X ≤ 7 | [Six and seven heavy vertices](Order67G11Seven.lean) |
| H ≤ 26 | X ≤ 10 | [Nine and ten heavy vertices](Order67G11EightNineTen.lean) |
| H ≤ 26 | X ≤ 11 | [Eight through eleven heavy vertices](Order67G11EightNineTenEleven.lean) |
| H ≤ 29 | Every vertex satisfies d(v) + b(v) ≤ 21 | [Width bound](Order67G11Frontier.lean) |
| H ≤ 29 | Every independent set in any one neighbourhood has size at most ten | [Local independence](Order67G11Frontier.lean) |
| H ≤ 29 | The graph has ordinary independence number at most ten | [Independence number](Order67G11Frontier.lean) |

## Why the local hypotheses work

In a counterexample all neighbourhoods are safe, so d ≤ 13. For each vertex, all its bare neighbours together with an independent set in its marked link form an ordinary independent set. Under the local independence hypothesis this gives b + k ≤ 10, where k is the maximum size in that link. The [profile bound](Order67G11FrontierContact.lean) then gives d + b ≤ 21. Global independence at most ten implies the local hypothesis directly.

Under the width bound there are no heavy vertices. A single [local scan at 29](Order67G11FrontierRank.lean) applies at 26, 27, 28 and 29 highs by [monotonicity](Order67G11FrontierMono.lean). The final population calculation uses the actual number of highs. Both the colourable and noncolourable cases have strictly negative upper bounds. The closest scaled value to zero is −33 in the colourable case.

## Four heavy vertices

The four-heavy certificate keeps eight regions and refits the small-core and the `M0`, `N0` and `L0` offers, leaving the existing `E0` and `COL0` bounds unchanged. All eight regions remain strictly negative; the largest value is `-3781912`. The endpoint is [Order67G11Quad.lean](Order67G11Quad.lean), with replay `python -B Order67G11QuadVerify.py`.

## Five heavy vertices

The five-heavy certificate keeps ten regions, including the unchanged-interface `E0` and second `N0` regions and refitted `Small5`, `M0`, `N0`, `L0` and `COL0` offers. All ten regions are strictly negative; the largest value is `-6526851`. The endpoint is [Order67G11Quint.lean](Order67G11Quint.lean), with replay `python -B Order67G11QuintVerify.py`.

## Six and seven heavy vertices

The seven-heavy certificate has fourteen regions checked at both heavy populations `x = 6` and `x = 7`. All fourteen are strictly negative at both populations. The endpoint is [Order67G11Seven.lean](Order67G11Seven.lean), with replay `python -B Order67G11SevenVerify.py`.

## Paying for two heavy vertices

The unrestricted degree range has a different cost at a vertex x with d(x) = b(x) = 10. Call a heavy vertex z missed at x if it is outside the closed neighbourhood of x and x and z have no common neighbour. The [insertion argument](Order67G11FrontierInsert.lean) and the [pointwise comparison](Order67G11DoubleActual.lean) track the same missed pairs in the raw and clipped estimates.

On the raw side, the bound 124 incurs a charge of four per missed pair. At the heavy end the [multiplicity bound](Order67G11TenDebit.lean) is five for b = 11, two for b = 12 and zero otherwise. Indeed, an independent set of missed roots can be added to the bare neighbours of z. The missed roots form a triangle-free graph, so six of them would give an independent triple and three would give an independent pair. The [weighted correction](Order67G11DoublePrice.lean) uses a maximum over the applicable contact prices. The raw estimate for degree thirteen also uses [the bound of 190](Order67G11DoubleRaw.lean) when b ≥ 9.

The [six certificates](Order67G11DoubleExact.lean) include a colourable case and use the actual value of X. The degree scan for this result imposes no width restriction.

## Nine and ten heavy vertices

The nine-heavy and ten-heavy certificates extend the 26-high exclusion from seven to ten heavy vertices. All 25 nine-heavy regions and all 34 ten-heavy regions are strictly negative. The nine-heavy population is checked at the endpoints `x = 0` and `x = 9`; convexity in the heavy count then gives negativity for every `x ≤ 9`, including `x = 8`. The largest endpoint value is `-1088112` at `x = 9` in region 18. The ten-heavy regions are checked directly at `x = 10`; the largest value is `-870703` in region 28.

The repeated pair tables are rechecked from literal natural-number entries in [Order67G11FastNat.lean](Order67G11FastNat.lean), with soundness proved against the original integer inequalities. The endpoint [Order67G11EightNineTen.lean](Order67G11EightNineTen.lean) gives both the safe set of size at least fourteen and the clique transversal of size at most 53 under `H ≤ 26` and `X ≤ 10`.

## Eleven heavy vertices

The eleven-heavy certificates extend the 26-high exclusion from ten to eleven heavy vertices. All 38 eleven-heavy regions are strictly negative at every heavy population `x = 8..11`; the largest value among them is `-500057` in region 20 at `x = 11`. The eleven-heavy pair tables are rechecked from literal natural-number entries in [Order67G11ElevenFastNat.lean](Order67G11ElevenFastNat.lean), with soundness proved against the original integer inequalities.

The endpoint [Order67G11EightNineTenEleven.lean](Order67G11EightNineTenEleven.lean) handles heavy counts at most seven with the seven-heavy certificate and heavy counts `8..11` with the eleven-heavy certificates. It gives both the safe set of size at least fourteen and the clique transversal of size at most 53 under `H ≤ 26` and `X ≤ 11`. Heavy populations above eleven remain unresolved in this frontier.

## Reproduction

The first two extensions and all three 29-high statements were compiled at `428b57df41642f07374f6e9652386b44ef642f76` using precompiled dependencies. The [driver](Order67G11Audit.lean) checked 820 imported project modules and 29,241 declarations. All 44 expected endpoint signatures matched, and the complete set of 55 arithmetic replays passed. This run used cached imports. A fresh source build needs its own manifest and logs.

Run the additional arithmetic checks at the repository root. They read the integer certificates and compare every rendered region with its checked-in Lean source.

```powershell
python -B Order67G11FrontierVerify.py
python -B Order67G11DoubleVerify.py
```
