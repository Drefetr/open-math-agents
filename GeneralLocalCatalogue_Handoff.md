# Hand-off: Discharge the `LocalCatalogue` residuals

## Starting point

The general layer now contains:

- `GeneralLocal.lean`: `Local n` reduced to two residual finite inputs:
  - `pathRank`
  - `roomFloor`
- All other `Local` fields are derived parametrically.
- `GeneralN.lean`: `general` theorem with no `sorry`.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Discharge `pathRank` and `roomFloor` parametrically.

## Required work

1. Inspect the order-67 sources:
   - `order67_lean/master/PathRank.lean` (or equivalent)
   - `order67_lean/master/Room.lean`

2. Derive parametric versions of:
   - `pathRank`
   - `roomFloor`

3. Remove them from `LocalCatalogue` once proved.

4. Update all consumers and smoke tests.

5. Keep the `N = 67` specialization exact.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and
  `Quot.sound`.

## Verification

- Compile all affected modules.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
