# Hand-off: Parameterise `strict`, `individual`, `weakPrice`, and `proper_gain`

## Starting point

The general layer now contains:

- `GeneralLower.lean`: cap-derived allowance, witness accounting, unified
  late bounds, and discharged `witnessDegree`.
- `GeneralLocal.lean`: parametric `exc_le`, `pathFloor`, `densityFloors`,
  `individual14`, `atLeast18`, `order_J`, `individual18`, and `LargeTests`.
- `GeneralN.lean`: `general` theorem with no `sorry`.

The order-67 proof in `order67_lean/` remains untouched. `Local` is still a
parameter.

## Objective

Parameterise the four remaining `Local` density/price sub-obligations:

1. `strict`
2. `individual`
3. `weakPrice`
4. `proper_gain`

These are the ingredients used by the already-parameterized `individual14`,
`individual18`, and related density transfers.

## Required work

1. Inspect the order-67 sources:
   - `order67_lean/lowerdensity/Density.lean`
   - `order67_lean/lowerdensity/Main.lean`
   - `order67_lean/master/Lower.lean` (for `proper_gain` usage)

2. For each of the four, define a parametric version in `GeneralLocal.lean`:
   - `strict`
   - `individual`
   - `weakPrice`
   - `proper_gain`

3. Ensure each uses the already-parametric:
   - `exc_le`
   - `pathFloor`
   - `densityFloors`
   - `individual14`
   - `atLeast18`
   - `order_J`
   - `individual18`

4. Add exact `N = 67` specializations for all four.

5. Update `GeneralImportSmoke.lean` and `GeneralN_Checkpoint.md`.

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
