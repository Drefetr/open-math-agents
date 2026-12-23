# Hand-off: Discharge colourability, cap equivalence, and exclusion

## Starting point

The general layer now contains:

- `GeneralContactEstimates.lean`: full parametric contact theory with no `sorry`.
- `GeneralAllowance.lean`: fully proved parametric allowance bound.
- `GeneralIntegration.lean`: integration skeleton with three remaining `sorry`s:
  - `safe_of_colourable_general`
  - `safe_of_exclusion_general`
  - `general_of_upper` exclusion branch.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Discharge the three remaining integration obligations by formalizing the
colourability, cap-equivalence, and exclusion incidence theory.

## Required work

1. Inspect the order-67 sources:
   - `order67_lean/threshold/Threshold.lean`
   - `order67_lean/adapters/*`
   - `order67_lean/master/Core.lean`
   - `order67_lean/master/Reduced.lean`
   - `order67_lean/master/Endpoint.lean`

2. Formalize parametric versions of:
   - colourable-to-safe-set bridge (`safe_of_colourable_general`);
   - cap equivalence (`cap_iff_no_largeSafe`);
   - capped noncolourable exclusion (`close_of_noObstruction` / `noObstruction`).

3. Connect these to the already-parametric recurrence, allowance, and contact
   estimates.

4. Keep the `N = 67` specialization exact.

5. Discharge the three `sorry`s in `GeneralIntegration.lean`.

6. Update `GeneralN_Checkpoint.md`.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile `GeneralIntegration.lean`.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
