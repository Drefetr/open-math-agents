# Hand-off: Rederive the allowance mass/width accounting

## Key result

Even using the exact universal triangle-free edge floor, the current
allowance inequality fails for large caps. At `N = R(3,C+1)` with
`C ≥ 17`, the left side exceeds the right by at least

```text
14(C−16)N − 30C + 100 > 0.
```

Thus the issue is not merely the comparison-floor table; the mass/width
accounting or the reachable-state domain must be re-derived.

The order-67 regression still passes.

## Objective

Rederive the allowance mass/width accounting, or prove a narrower
reachable-state domain, so that the parametric bound is valid.

## Required work

1. Inspect the order-67 mass/width accounting:
   - `order67_lean/master/Allowance.lean`
   - `order67_lean/master/Budget.lean`
   - `order67_lean/master/Drop.lean`
   - `order67_lean/master/Debt.lean`
   - `order67_lean/master/LiveGain.lean`
   - `order67_lean/master/Payment.lean`

2. Identify the exact incidence identities that produce the mass/width
   constants.

3. Derive `N`-dependent versions that are valid for the actual
   reachable states, not just universal graph bounds.

4. Update `GeneralAllowance.lean` and re-run the `N = 67` enumeration.

5. Update `GeneralN_Checkpoint.md`.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and
  `Quot.sound`.

## Verification

- Compile `GeneralAllowance.lean`.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
