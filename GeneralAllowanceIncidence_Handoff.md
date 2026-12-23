# Hand-off: Derive allowance constants from deletion incidence identities

## Starting point

The general layer now contains:

- `GeneralAllowance.lean`: generalized allowance recurrence with proved
  `allowance0_mono`, `allowance_pair`, `allowance_mono`, and `allowance_step`.
  `allowance_bound` is a meaningful parametric target with provisional
  constants.
- `GeneralContactEstimates.lean`: incidence-derived contact coefficients and
  `N = 67` sanity checks.
- `GeneralIntegration.lean`: integration skeleton.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Replace the provisional allowance constants with formulas derived from the
deletion incidence identities, then prove at least the `N = 67` specialization
as a sanity check.

## Background from the order-67 proof

The original allowance bound is:

```lean
7 * (1336 - 4 * (ComparisonFloors.val ComparisonFloors.strong13 (67-(n+1)) : Int)
      - 36 * ((n : Int)+1) + 2 * allowance n g) ≤
3 * (27+(n : Int)) + 16 * (18+8*(n : Int)) + 7*g -
  (if n ≤ 9 then 107 else 57)
```

The constants arise from:

- active order `27 + n`;
- deletion-depth payment `18 + 8*n`;
- slack increment `13`;
- base active order `27`;
- debt offset/cutoffs `107` and `57`;
- comparison floor `strong13`.

## Required work

1. Inspect the original deletion incidence identities:
   - `order67_lean/master/Allowance.lean`
   - `order67_lean/master/Budget.lean`
   - `order67_lean/master/Drop.lean`
   - `order67_lean/master/Debt.lean`
   - `order67_lean/master/LiveGain.lean`
   - `order67_lean/master/Payment.lean`

2. Derive `N`-dependent formulas for the provisional constants:
   - `massConstant`
   - `payPerDeletion`
   - `widthScale`
   - `cutoffHigh`
   - `cutoffLow`
   - `deletionDepthBase`
   - `comparisonFloor`
   - `maxDeletionDepth`
   - `maxDebt`

   Each formula should:
   - specialize to the original value when `N = 67`;
   - be justified by the deletion incidence identities, not arbitrary scaling.

3. Update `GeneralAllowance.lean`:
   - replace the provisional constants;
   - keep `allowance0_mono`, `allowance_pair`, `allowance_mono`, and
     `allowance_step` compiling;
   - document the derivation in comments.

4. Prove a concrete sanity check:
   - For `N = 67`, prove that the generalized `allowance_bound` reduces to
     the original `Allowance.allowance_bound` inequality.
   - This may be done by simplification or direct computation.

5. If possible, prove `allowance_bound` for the `N = 67` case as a corollary.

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
- Update `GeneralN_Checkpoint.md` with the derived formulas and remaining
  obligations.

## Non-goals

- Discharging `Local`, `Lower`, or `Local28`.
- Proving the full parametric allowance bound for all `N`.
- Replacing the order-67 circulant witness.
- Claiming an unconditional theorem.
