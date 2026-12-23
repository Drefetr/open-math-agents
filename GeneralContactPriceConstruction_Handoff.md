# Hand-off: Formalize the contact price/construction obligations

## Starting point

The general layer now contains:

- `GeneralContactEstimates.lean`: full parametric contact objects, dual
  certificate, floor/fuel certificate, and graph repair/fuel incidence
  construction, with no `sorry`.
- `GeneralIntegration.lean`: integration skeleton with three remaining `sorry`
  obligations.
- `GeneralAllowance.lean`: fully proved parametric allowance bound.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Formalize the remaining price/construction obligations needed to instantiate
the contact incidence layer from an actual graph, mirroring the order-67
`Fuel`, `FuelAssignment`, `FuelClean`, and `ActiveFive` theory.

## Required work

1. Inspect the order-67 price/construction layer:
   - `order67_lean/master/Fuel.lean`
   - `order67_lean/master/FuelAssignment.lean`
   - `order67_lean/master/FuelClean.lean`
   - `order67_lean/master/ActiveFive.lean`
   - `order67_lean/master/HistoricContacts.lean`

2. Derive parametric versions of:
   - the fuel split / reverse payment;
   - the private bare repair / Hall matching argument;
   - the active-five bare-vertex bound;
   - the purity/contact bounds at higher bare degrees.

3. Construct the corresponding `ContactFloorFuelIncidence` fields from an
   ambient graph and its contact data.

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
