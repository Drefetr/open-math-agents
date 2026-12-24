# Hand-off: Discharge the five remaining `Local` fields

## Starting point

The general layer now contains:

- `GeneralLocal.lean`: structured `Local n` with five remaining explicit
  fields:
  - `rank`
  - `largeFloor`
  - `omittedGain`
  - `transfer`
  - `fixedFloor`
- Many parametric density, price, spanning, live-deletion, crossing, and
  packaged-result lemmas.
- `GeneralN.lean`: `general` theorem with no `sorry`.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Discharge all five remaining fields parametrically, eliminating the
`Local n` parameter as much as possible.

## Required work

1. Inspect the order-67 sources for each field:
   - `rank`: `order67_lean/lowerdensity/Density.lean`, `RankBound`
   - `largeFloor`: `LowerDensity.individual`, `LowerDensity.individual18`
   - `omittedGain`: `LowerDensity.omittedGain`
   - `transfer`: `LowerDensity.transfer`, `LowerDensity.original`
   - `fixedFloor`: `Room.lean`, `Lower.fixed_facts`

2. For each field, define a parametric theorem in `GeneralLocal.lean` and use
   it to remove the field from `Local n`.

3. Update all consumers in `GeneralLower.lean`, `GeneralNoObstruction.lean`,
   `GeneralIntegration.lean`, and smoke tests.

4. Keep exact `N = 67` specializations.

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
