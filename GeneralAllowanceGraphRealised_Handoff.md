# Hand-off: Replace the numerical floor with a graph-realised condition

## Obstruction found

Even with the cap-13 table, the numerical `general_lower` requirement conflicts
with the universal triangle-free edge floor for large `C`. At
`N = R(3,C+1)`, `m = N-1`, the required bound

```text
F(C,m) ≥ (C-3)(m+C-3)/2
```

conflicts with `F(C,m) ≤ C m / 2` whenever `3m < (C-3)^2`, which holds for
sufficiently large `C` by Ajtai–Komlós–Szemerédi.

Thus the comparison floor cannot be imported as a universal graph bound.

## Suggested correction

- Retain the cap-13 regression exactly.
- Replace `general_lower` with a **graph-realised condition** on the actual
  deletion remainder.
- Derive the mass coefficient from the real incidence identity, not from the
  numerical inequality.

## Required work

1. Inspect the order-67 incidence identities:
   - `order67_lean/master/Allowance.lean`
   - `order67_lean/master/Budget.lean`
   - `order67_lean/master/Drop.lean`
   - `order67_lean/master/Debt.lean`
   - `order67_lean/master/LiveGain.lean`
   - `order67_lean/master/Payment.lean`

2. Identify the actual restriction on the deletion remainder that makes the
   floor valid.

3. Replace `CertifiedFloor` with a graph-realised condition.

4. Derive the mass coefficient from the incidence identity.

5. Update `allowance_bound` and all consumers.

6. Re-run the `N = 67` enumeration and verification.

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
