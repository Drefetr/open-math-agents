# Order 67 · Witness order and threshold integration

Import `order67_lean.integration.Integration06` for both modules. They use
Lean's Init and the relation model from the [reduction](../reduction/README.md).
The conclusion `Threshold.NoObstruction` is **conditional**. The arguments
below remain visible in the theorem types.

## Starting at 30 highs

In [Room30.lean](Room30.lean), open `Erdos151.Order67.Exterior41`.
The support of an individual minimal witness Q has size N. A witness has
an edge and therefore a triangle. Each corner has degree at least eight
in Q. Each supported vertex meets at most two corners by K₄-freeness.
Summing incidences gives 24 ≤ 2N. Thus `twelve_of_witness` gives N ≥ 12
without a cap or high-count assumption.

At h ≥ 30 the selected 41-set has at most 11 lows. The strict inequality
41 − h < N gives `room_of_30`. At 29 highs the estimate allows 12 lows,
so it no longer supplies strict inequality. In the capped host this
permits the inherited colouring argument before proving h ≥ 33.

* `order27_of_30` also requires the four fields of
  [Inputs](../exterior41/Transfer.lean). They are private groups, the
  65-edge failure bound, link coverage and the matching price proof.
* `entry30` gives h ≤ 40 under those inputs and noncolourability.
* `original_floor30` accepts the four inputs on completed hosts with
  at least 30 highs. It transports the resulting order floor of 27 back
  along equality of labelled witness families. The high count may rise.

## Assembling the obstruction theorem

[Integration06.lean](Integration06.lean) exports
`Erdos151.Order67.Threshold.combine`. It consumes the original graph G
and the **same** completed graph F from [Output](../threshold/Residual.lean).
Its three arguments are independent proof obligations.

| Argument | Required result |
| --- | --- |
| `lower` | Every original capped noncolourable K₄-free G has at least 33 highs. The order floor above can assist at 30–32. |
| `inputs` | For completed F with h ≥ 33 supply one catalogue with all four fields, plus `Floor125`, `Hall27` and `Histogram27` from [Exterior41](../exterior41/Exterior41.lean). |
| `slices` | Rule out G and F with this output, 33 ≤ h ≤ 39 and every individual witness in F of order at least 28. This includes graph coverage and exclusion soundness. |

The inputs at h ≥ 33 alone cannot justify invoking `original_floor30` at
30–32. Prove the four common fields from h ≥ 30 to reuse them in both
places. The bounds on F follow from monotonicity and the conditional
order-28 argument. No second completion is chosen.

In a project importing [Threshold](../threshold/Threshold.lean) as well,
`Threshold.threshold67 (Threshold.combine lower inputs slices) hH G h4`
still requires `hH : Erdos151.H 67 = 14` and K₄-freeness. The focused
integration check stops at the relation-level obstruction interface.

## Reproduction

From the repository root with Lean 4.33.1 on PATH, or with LEAN set to
its absolute executable path, run

```sh
python3 -B order67_lean/integration/check.py
```

The driver follows imports into a fresh temporary output tree. It treats
warnings as errors and checks the [consumer](Consumer.lean), the 29/30
boundary and all six transitive axiom reports. Only propext,
Classical.choice and Quot.sound are allowed. No Mathlib cache or broad
historical build is required.
