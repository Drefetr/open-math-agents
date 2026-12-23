# Hand-off: Discharge the contact estimates parametrically

## Starting point

The general layer now contains:

- `GeneralAllowance.lean`: allowance recurrence and a fully proved parametric
  `allowance_bound` (finite base for `N = 67..75`, analytic proof for
  `N ≥ 76`).
- `GeneralContactEstimates.lean`: incidence-derived contact coefficients and
  `N = 67` sanity checks, but `width_contact_inequality` and
  `contact_inequality` still have `sorry`.
- `GeneralIntegration.lean`: integration skeleton.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Discharge `width_contact_inequality` and `contact_inequality` as parametric
theorems, following the same finite-base-plus-analytic-tail pattern used for
`allowance_bound`.

## Required work

1. Inspect the order-67 contact incidence identities:
   - `order67_lean/master/ContactBridge.lean`
   - `order67_lean/master/ContactBounds.lean`
   - `order67_lean/master/ContactFloor.lean`
   - relevant `H34` modules.

2. Derive closed-form lower/upper bounds for the contact coefficients and
   right-hand side as functions of `N`.

3. Prove monotonicity/tail properties needed for an analytic proof for
   sufficiently large `N`.

4. Establish a finite base range (for example `N = 67..75`) by enumeration.

5. Combine the finite base and analytic tail into parametric proofs of
   `width_contact_inequality` and `contact_inequality`.

6. Keep the `N = 67` specialization exact.

7. Update `GeneralN_Checkpoint.md`.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile `GeneralContactEstimates.lean`.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
