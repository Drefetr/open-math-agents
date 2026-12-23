# Hand-off: Deep derivation of allowance constants

## Starting point

The general layer contains:

- `GeneralAllowance.lean`: recurrence and `N = 67` sanity checks.
- `allowance_bound` still uses constants that fail for `N = 68`.
- `GeneralContactEstimates.lean`: incidence-derived contact coefficients with
  `N = 67` sanity checks.
- `GeneralIntegration.lean`: integration skeleton.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Derive the allowance constants directly from the deletion incidence identities,
not from heuristic scaling.

## Required work

1. Map each constant to a specific incidence quantity in the order-67 proof:
   - `activeBase`: initial active order.
   - `denominatorOffset`: active order plus one.
   - `slackIncrement`: live marked degree payment.
   - `baseAllowance`: base live allowance.
   - `massConstant`: width/mass constant.
   - `payPerDeletion`: per-deletion payment.
   - `widthScale`: width/contact scale.
   - `cutoffHigh`, `cutoffLow`: excess cutoffs.
   - `deletionDepthBase`: deletion-depth base.
   - `maxDeletionDepth`: maximum deletion depth.
   - `maxDebt`: debt bound.
   - `comparisonFloor`: strong13 comparison floor.

2. For each, write the exact identity used in the order-67 proof and express
   every fixed number (`67`, `27`, `18`, `13`, `107`, `57`, etc.) as a
   function of `N` and the other derived quantities.

3. Update `GeneralAllowance.lean` with the corrected formulas.

4. Prove `N = 67` sanity checks.

5. Test a restricted enumeration (`N = 67, 68`) before claiming success.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.

## Verification

- Compile `GeneralAllowance.lean`.
- Run a restricted scan for at least `N = 67, 68`.
- Update `GeneralN_Checkpoint.md`.
