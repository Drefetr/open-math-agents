# Hand-off: Discharge the `witnessDegree` obligation

## Starting point

The general layer now contains:

- `GeneralLower.lean`: corrected support bound with `active_not_high_of_cap`,
  `supportSize_add_highCount_le`, and an open `witnessDegree` obligation under
  the actual safe-set cap.
- `GeneralN.lean`, `GeneralRecurrence.lean`, `GeneralContactEstimates.lean`,
  `GeneralColourability.lean`, `GeneralIntegration.lean`: no `sorry`.
- `GeneralHypothesisEquivalence67.lean`: no `sorry`.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Discharge `witnessDegree` parametrically.

## Required work

1. Inspect the order-67 sources for witness-degree bounds:
   - `order67_lean/master/WitnessCore.lean` or equivalent
   - `order67_lean/master/Room.lean`
   - `order67_lean/master/LowerDensity.lean`

2. Derive a parametric version of the witness-degree bound under the safe-set
   cap `safeSetCap n = Erdos151.H n - 1`.

3. Prove `witnessDegree` (or its general analogue) and use it to complete
   `supportSize_add_highCount_le` without the open obligation.

4. Keep the `N = 67` specialization exact.

5. Update `GeneralLower.lean`, `GeneralImportSmoke.lean`, and
   `GeneralN_Checkpoint.md`.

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
