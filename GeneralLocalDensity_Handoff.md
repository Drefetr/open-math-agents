# Hand-off: Discharge a `Local` density sub-obligation

## Starting point

The general layer now contains:

- `GeneralLower.lean`: parametric `Lower` with generalized `through32` and
  `lower33`, and discharged `witnessDegree`.
- `GeneralLocal.lean`: structured `Local n`, integrated into `Inputs n`.
- `GeneralN.lean`: `general` theorem with no `sorry`.

The order-67 proof in `order67_lean/` remains untouched. `Local` is still a
parameter.

## Objective

Discharge one small, concrete `Local` density sub-obligation parametrically.

## Required work

1. Inspect `order67_lean/master/Local.lean` and `LowerDensity`-related modules.

2. Identify a small lemma that can be generalized without the full local
   census, for example:
   - a density bound;
   - a path-floor transfer;
   - a strictness/parity condition.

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
