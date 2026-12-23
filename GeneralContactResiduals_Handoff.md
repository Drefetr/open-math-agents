# Hand-off: Discharge the remaining contact construction residuals

## Starting point

The general layer now contains:

- `GeneralContactEstimates.lean`: full parametric contact objects, dual
  certificate, floor/fuel certificate, graph repair/fuel incidence, and
  price/construction theory, with no `sorry`.
- `GraphContactConstruction` packages the remaining residual inputs:
  safe-set cap discharge, tight-root full-column/clean-support outputs, local
  price rows, pair-charge antisymmetry, and aggregate price budget.
- `GeneralIntegration.lean`: integration skeleton with three remaining `sorry`s.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Discharge the residual inputs in `GraphContactConstruction` so that the
construction bridge can be instantiated from an actual graph.

## Required work

1. Inspect the order-67 sources for each residual input:
   - safe-set cap discharge: `order67_lean/master/SafeSet` or equivalent
   - tight-root outputs: `order67_lean/master/FuelAssignment`, `FuelClean`
   - local price rows: `order67_lean/master/ContactBounds`, `HistoricContacts`
   - pair-charge antisymmetry: `order67_lean/master/ContactBridge`
   - aggregate price budget: `order67_lean/master/Fuel`, `ActiveFive`

2. Formalize parametric versions of each residual input.

3. Construct `GraphContactConstruction` fields from an ambient graph and its
   contact data.

4. Keep the `N = 67` specialization exact.

5. Update `GeneralIntegration.lean` and `GeneralN_Checkpoint.md`.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile `GeneralContactEstimates.lean` and `GeneralIntegration.lean`.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
