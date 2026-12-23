# Hand-off: Derive contact constants from incidence identities

## Starting point

The general layer now contains:

- `GeneralAllowance.lean`: generalized allowance recurrence with proved
  `allowance0_mono`, `allowance_pair`, `allowance_mono`, and `allowance_step`.
  `allowance_bound` is now a meaningful parametric target with provisional
  constants.
- `GeneralContactEstimates.lean`: provisional `N`-dependent coefficients:
  - `widthBase N = 18 * N`
  - `contactCoeffX N = 2 * (N / 5)`
  - `contactCoeffD N = N / 4 + 1`
  - `contactRhs N` is currently not listed in the reported implementation and
    should be checked/repaired if missing.
- `width_contact_inequality` and `contact_inequality` are documented `sorry`
  targets.
- `GeneralIntegration.lean` consumes the above bridges.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Replace the provisional contact constants with formulas derived from the
incidence identities used in the order-67 proof, then prove at least one
concrete specialization as a sanity check.

## Background from the order-67 proof

The order-67 contact inequality is:

```text
26 X + 17 D ≤ 2856
```

where:

- `X` is pure excess;
- `D` is active debt;
- the coefficients come from vertex-degree and contact incidence identities;
- `2856` comes from the fixed vertex count `67` and degree caps.

The width inequality is:

```text
W + 2 D ≤ 1206 + e + 2 X
```

## Required work

1. Inspect the order-67 incidence identities:
   - `order67_lean/master/ContactBridge.lean`
   - `order67_lean/master/ContactBounds.lean`
   - `order67_lean/master/ContactFloor.lean`
   - relevant `H34` modules under `order67_unified_interval/by_high/H34/`

2. Derive `N`-dependent formulas for:
   - `contactCoeffX N`
   - `contactCoeffD N`
   - `contactRhs N`
   - `widthBase N`

   Each formula should:
   - specialize to `26`, `17`, `2856`, and `1206` respectively when `N = 67`;
   - be justified by the incidence identities, not by arbitrary scaling.

3. Update `GeneralContactEstimates.lean`:
   - replace the provisional coefficients;
   - keep `coefficients_pos` compiling;
   - document the derivation in comments.

4. Prove a concrete sanity check:
   - For `N = 67`, prove that the generalized inequality reduces to the
     original `26 X + 17 D ≤ 2856`.
   - This may be done by a direct computation/decidability proof or by
     simplification using the derived formulas.

5. If possible, prove `contact_inequality` for the `N = 67` case as a
   corollary of the sanity check.

## Constraints

- Do not modify `order67_lean/`.
- Do not edit generated price tables.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile `GeneralContactEstimates.lean`.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md` with the derived formulas and remaining
  obligations.

## Non-goals

- Discharging `Local`, `Lower`, or `Local28`.
- Proving the full parametric contact inequality for all `N`.
- Replacing the order-67 circulant witness.
- Claiming an unconditional theorem.
