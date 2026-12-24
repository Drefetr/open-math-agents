# Hand-off: Use a certified comparison floor in the allowance bound

## Encouraging result

Replaying all 2,376 order-67 allowance cases (`0 ≤ k ≤ 10`,
`0 ≤ g ≤ 215`) with the new cap-derived recurrence and the original
`strong13` comparison table passes with minimum margin 5.

Therefore the genuine order-67 comparison floor should be preserved at
`C = 13`, and the general inequality should be parameterised over a
certified comparison-floor function for general `C`, rather than the
imposed linear tail.

## Objective

Replace the current `comparisonFloor` implementation with a certified
comparison-floor interface, while retaining the order-67 table exactly.

## Required work

1. Define a certified comparison-floor function `certifiedFloor C m`.
2. Require:
   - `certifiedFloor 13 m = strong13Table.getD m 0`;
   - monotonicity in `m`;
   - the bounds needed by `allowance_bound`.
3. Update `allowance_bound` to use `certifiedFloor` instead of the
   table-plus-tail.
4. Re-run the `N = 67` enumeration and at least one additional `N`.
5. Update `GeneralN_Checkpoint.md`.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and
  `Quot.sound`.

## Verification

- Compile `GeneralAllowance.lean`.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
