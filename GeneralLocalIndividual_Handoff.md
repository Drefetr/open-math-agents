# Hand-off: Discharge a `Local` individual-witness sub-obligation

## Starting point

The general layer now contains:

- `GeneralLocal.lean`: parametric `exc_le`, `pathFloor`, `densityFloors`,
  `individual14`, and `atLeast18`.
- `GeneralLower.lean`: cap-derived allowance, witness accounting, and
  unified late bounds.
- `GeneralN.lean`: `general` theorem with no `sorry`.

The order-67 proof in `order67_lean/` remains untouched. `Local` is still a
parameter.

## Objective

Discharge one further small `Local` sub-obligation, building on the new
density and strictness lemmas.

## Required work

1. Inspect `order67_lean/master/LowerDensity.lean` and related local modules.

2. Identify a small individual-witness bound that can be generalized using
   `exc_le`, `pathFloor`, `densityFloors`, `individual14`, and
   `atLeast18`.

3. Formalize the parametric version in `GeneralLocal.lean`.

4. Keep the `N = 67` specialization exact.

5. Update `GeneralImportSmoke.lean` and `GeneralN_Checkpoint.md`.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and
  `Quot.sound`.

## Verification

- Compile the updated modules.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
