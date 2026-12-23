# Hand-off: Discharge the contact witnesses

## Starting point

The general layer now contains:

- `GeneralContactEstimates.lean`: sound conditional parametric theorems
  `width_contact_inequality` and `contact_inequality`, with no `sorry`.
  Their open obligations are the witnesses `WidthIncidence` and
  `ContactPriceCertificate`.
- `GeneralIntegration.lean`: updated bridges accepting those witnesses.
- `GeneralAllowance.lean`: fully proved parametric allowance bound.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Discharge `WidthIncidence` and `ContactPriceCertificate` parametrically, or
establish a finite-base-plus-analytic structure for them.

## Required work

1. Inspect the order-67 incidence identities:
   - `order67_lean/master/ContactBridge.lean`
   - `order67_lean/master/ContactBounds.lean`
   - `order67_lean/master/ContactFloor.lean`
   - `order67_unified_interval/by_high/H34/*`

2. Derive `N`-dependent versions of:
   - the mass identity and nonactive pure-excess bound (`WidthIncidence`);
   - the vertex-indexed nonnegative decomposition and local dual price bounds
     (`ContactPriceCertificate`).

3. Prove or state the witnesses parametrically, following the same
   finite-base-plus-analytic-tail pattern used for `allowance_bound`.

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
