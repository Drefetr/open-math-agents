# Hand-off: Correct the N-dependent allowance constants

## Starting point

The general layer contains:

- `GeneralAllowance.lean`: generalized allowance recurrence with proved
  `allowance0_mono`, `allowance_pair`, `allowance_mono`, and `allowance_step`.
- `allowance_bound` is a parametric target, but its current constants are
  provisional and do not satisfy the inequality for `N = 68, 69, 70`.
- `GeneralContactEstimates.lean`: incidence-derived contact coefficients with
  `N = 67` sanity checks.
- `GeneralIntegration.lean`: integration skeleton.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Derive the correct `N`-dependent allowance constants from the deletion
incidence identities, replacing the current provisional formulas.

## Required work

1. Re-examine the order-67 deletion incidence identities:
   - `order67_lean/master/Allowance.lean`
   - `order67_lean/master/Budget.lean`
   - `order67_lean/master/Drop.lean`
   - `order67_lean/master/Debt.lean`
   - `order67_lean/master/LiveGain.lean`
   - `order67_lean/master/Payment.lean`

2. For each provisional constant, identify the exact incidence quantity it
   represents:
   - `activeBase`
   - `denominatorOffset`
   - `slackIncrement`
   - `baseAllowance`
   - `massConstant`
   - `payPerDeletion`
   - `widthScale`
   - `cutoffHigh`
   - `cutoffLow`
   - `deletionDepthBase`
   - `maxDeletionDepth`
   - `maxDebt`

3. Derive formulas in terms of `N` and the Ramsey/deletion parameters.

4. Update `GeneralAllowance.lean` with the corrected formulas and document the
   derivation.

5. Prove or at least state `N = 67` sanity checks for all constants.

6. Only after the constants are corrected, attempt a restricted finite
   enumeration again.

## Constraints

- Do not modify `order67_lean/`.
- Do not edit generated price tables.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile `GeneralAllowance.lean`.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
