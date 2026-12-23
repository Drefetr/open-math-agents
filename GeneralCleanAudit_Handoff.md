# Hand-off: Full clean verification of the general layer

## Starting point

The general layer is now largely complete:

- `GeneralN.lean`: `Erdos151.General.general` proved without `sorry`.
- `GeneralIntegration.lean`: no remaining `sorry`.
- `GeneralHypothesisEquivalence67.lean`: `toInputs_rightInverse` discharged.
- `GeneralAllowance.lean`, `GeneralContactEstimates.lean`,
  `GeneralColourability.lean`: no `sorry`.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Run a full clean verification pass over the general layer, including the
hypothesis-equivalence module against the actual order-67 master oleans.

## Required work

1. Build all general modules from a clean state:
   - `GeneralN.lean`
   - `GeneralRecurrence.lean`
   - `GeneralAllowance.lean`
   - `GeneralContactEstimates.lean`
   - `GeneralColourability.lean`
   - `GeneralIntegration.lean`
   - `GeneralSpecialization67.lean`
   - `GeneralHypothesisEquivalence67.lean`
   - `GeneralImportSmoke.lean`

2. Collect `#print axioms` reports for all target theorems.

3. Verify that reports contain only `propext`, `Classical.choice`, and
   `Quot.sound`.

4. Run an `rg` scan for `sorry`, `admit`, and `native_decide` in the general
   layer.

5. Rebuild `GeneralHypothesisEquivalence67.lean` against the actual
   `order67_lean.master.Master` oleans, not a flat cache.

6. Update `GeneralN_Checkpoint.md` with the clean verification results.

## Constraints

- Do not modify `order67_lean/`.
- Do not edit generated price tables.
- Keep the proof conditional and auditable.

## Verification

- All general modules compile from a clean state.
- Axiom reports are limited to `propext`, `Classical.choice`, and `Quot.sound`.
- No `sorry` or `admit` remains in the general layer.
- `GeneralN_Checkpoint.md` is updated.
