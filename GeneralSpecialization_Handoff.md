# Hand-off: Specialize the general theorem to n = 67

## Starting point

The general layer now contains:

- `GeneralN.lean`: conditional theorem skeleton `Erdos151.General.general`.
- `GeneralRecurrence.lean`: deletion recurrence and proved
  `eventual_colourable_remainder`.
- `GeneralAllowance.lean`: generalized allowance recurrence with proved
  `allowance0_mono`, `allowance_pair`, `allowance_mono`, `allowance_step`, and
  `N = 67` sanity checks.
- `GeneralContactEstimates.lean`: incidence-derived contact coefficients and
  `N = 67` sanity checks.
- `GeneralIntegration.lean`: general `of_upper`-style proof path.

The order-67 proof in `order67_lean/` remains untouched and is the target
specialization.

## Objective

Create a specialization module, e.g. `GeneralSpecialization67.lean`, that shows the
general theorem at `N = 67` recovers the order-67 master theorem.

## Required work

1. Instantiate `Erdos151.General.general` at `n = 67`.

2. Instantiate the recurrence, allowance, and contact-estimate constants at
   `N = 67` and show they reduce to the order-67 constants:
   - active order `27`;
   - slack increment `13`;
   - base active order `27`;
   - debt cutoffs `107` and `57`;
   - contact coefficients `26`, `17`, `2856`;
   - width base `1206`.

3. Connect the general hypotheses to the order-67 hypotheses:
   - `Erdos151.General.Inputs 67` should imply or be equivalent to the
     combination of `Local`, `Lower`, and `Local28` used by
     `Master.master67`.
   - The high-count hypothesis should reduce to the excluded range
     `33, …, 39`.

4. Show that `general_of_upper 67` has the same conclusion as
   `Master.master67`:
   ```lean
   G.cliqueTransversalNumber ≤ 67 - Erdos151.H 67
   ```

5. Keep the proof conditional:
   - Do not discharge `Local`, `Lower`, or `Local28`.
   - The specialization should make explicit that the general open obligations
     are exactly the order-67 open obligations at `n = 67`.

## Constraints

- Do not modify `order67_lean/`.
- Do not edit generated price tables.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile `GeneralSpecialization67.lean`.
- Run an import smoke test including `order67_lean.master.Master`.
- Update `GeneralN_Checkpoint.md` with the specialization status.

## Non-goals

- Discharging `Local`, `Lower`, or `Local28`.
- Proving the full parametric theorem for all `n`.
- Replacing the order-67 circulant witness.
- Claiming an unconditional theorem.
