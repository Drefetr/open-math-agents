# Hand-off: Correct the debt and contact incidence identities

## Obstruction / inconsistency

The general layer currently uses:

- `graphDebt` based on `5 - b`;
- `graphContactDebtAt` clipping at zero;
- contact coefficient `D` based on `n / 4 + 1`.

These quantities need not agree beyond order 67. The corrected parametrisation
should use the safe-set cap `C = H(n) - 1`.

## Suggested identities

Let:

- `C = H(n) - 1`;
- `D = Σ_active (C - 8 - b)`;
- `X = Σ_inactive max(0, d - (C - 4))`;
- `E = Σ_active (markedDegree - 8)` (full ambient marked excess on the active set).

Then the incidence identity should be:

```text
W + 2D ≤ (2C - 8)n + E + 2X
```

At `C = 13` this recovers `18n`, matching the order-67 proof.

If `e` denotes induced marked excess, use `E = e + crossing marks`; do not
silently drop the crossing-mark term.

## Required work

1. Inspect all uses of:
   - `graphDebt`
   - `graphContactDebtAt`
   - contact coefficient `D`
   - `WidthIncidence`
   - `ContactDualCertificate`
   - `ContactFloorFuelCertificate`
   - `GraphContactConstruction`
   - `GraphContactResiduals`

2. Replace the fixed `5 - b` debt with `C - 8 - b`.

3. Replace the clipped `graphContactDebtAt` with the corresponding expression
   in terms of `C`.

4. Replace the contact coefficient `D` with `C + 4` (or the incidence-derived
   equivalent).

5. Update the width identity to:

```text
W + 2D ≤ (2C - 8)n + E + 2X
```

and keep the crossing-mark term explicit when using induced excess `e`.

6. Update the `N = 67` specializations and verify they recover:
   - `26 X + 17 D ≤ 2856`
   - `W + 2D ≤ 1206 + e + 2X` (with crossing marks handled correctly).

7. Re-run the verification pass.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and
  `Quot.sound`.

## Verification

- Compile all affected general modules.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
