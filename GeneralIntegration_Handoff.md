# Hand-off: Integrate the general recurrence, allowance, and contact estimates

## Starting point

The general layer now contains:

- `GeneralN.lean`: conditional theorem skeleton `Erdos151.General.general`, with
  `Inputs n` bundling `«local»`, `lower`, `local28`, and `highCount`.
- `GeneralRecurrence.lean`: deletion-recurrence interface and
  `eventual_colourable_remainder`.
- `GeneralAllowance.lean`: generalized allowance recurrence, base monotonicity,
  and parametric targets.
- `GeneralContactEstimates.lean`: provisional `N`-dependent contact coefficients
  and parametric inequality targets.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Create an integration module, e.g. `GeneralIntegration.lean`, that assembles the
above pieces into a general `of_upper`-style proof path:

```lean
theorem general_of_upper
    (n : ℕ)
    (inputs : Erdos151.General.Inputs n)
    (upper : Erdos151.H n ≤ ...)   -- or use Erdos151.H n directly
    (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n
```

The proof may use `sorry` only at explicitly marked open obligations, but the
module should make the dependency structure explicit.

## Required work

1. Define a general safe-set/colourable remainder bridge:
   - Mirror `Threshold.safe_of_colourable` and `safe_fourteen_of_exclusion`.
   - Keep the Ramsey term as `Erdos151.H n`, not a fixed number.
   - Keep the high-count threshold as `Erdos151.General.h n` or the `highCount`
     hypothesis.

2. Connect the deletion recurrence to the threshold:
   - Use `GeneralRecurrence.State`, `DeletionStep`, and
     `eventual_colourable_remainder`.
   - State where the allowance bound and contact estimates are consumed.
   - Make the base-case assumption `SmallOrderBase n` an explicit parameter or
     field.

3. Connect the allowance recurrence:
   - Use `GeneralAllowance.allowance` and the (eventually proved)
     `allowance_mono` / `allowance_step` targets.
   - Make clear which constants are provisional.

4. Connect the contact estimates:
   - Use `GeneralContactEstimates.contact_inequality` and
     `width_contact_inequality`.
   - State them as hypotheses or targets, not as discharged facts.

5. Preserve conditionality:
   - `Inputs n` must remain the carrier of open obligations.
   - Do not add global axioms.
   - Do not remove the `sorry` from `general` unless all dependencies are
     actually proved.

## Suggested module structure

- `GeneralIntegration.lean`
  - imports `GeneralN`, `GeneralRecurrence`, `GeneralAllowance`,
    `GeneralContactEstimates`
  - defines `GeneralInputs` or reuses `Erdos151.General.Inputs`
  - defines `general_of_upper`
  - includes comments marking each open obligation
  - contains no finite enumeration

## Constraints

- Do not modify `order67_lean/`.
- Do not edit generated price tables.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all new modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile `GeneralIntegration.lean` with the pinned toolchain.
- Run a basic import smoke test.
- Update `GeneralN_Checkpoint.md` with the new module and remaining hypotheses.

## Non-goals

- Discharging `Local`, `Lower`, or `Local28`.
- Proving the parametric allowance or contact inequalities.
- Replacing the order-67 circulant witness.
- Claiming an unconditional theorem.
