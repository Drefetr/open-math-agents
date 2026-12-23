# Hand-off: Equate general inputs with order-67 hypotheses at n = 67

## Starting point

The general layer now contains:

- `GeneralN.lean`: conditional theorem skeleton.
- `GeneralRecurrence.lean`, `GeneralAllowance.lean`,
  `GeneralContactEstimates.lean`: recurrence and certificate layers.
- `GeneralIntegration.lean`: general `of_upper`-style proof path.
- `GeneralSpecialization67.lean`: instantiates the general theorem at `n = 67`
  and records constant reduction.

The order-67 proof in `order67_lean/` remains untouched.

## Objective

Create a module, e.g. `GeneralHypothesisEquivalence67.lean`, that makes explicit
the equivalence between `Erdos151.General.Inputs 67` and the order-67
hypotheses `Local`, `Lower`, and `Local28`.

## Required work

1. Import both:
   - `GeneralSpecialization67`
   - `order67_lean.master.Master`

2. Define a structure or theorem stating that an `Inputs 67` value corresponds
   to a triple `(catalogues : Local) (lower : Lower) (local28 : Local28 catalogues)`.

3. Define the reverse direction: from the order-67 triple to an `Inputs 67`
   value, including the high-count hypothesis.

4. Prove (or state as a target with `sorry`) that these translations are
   inverses, at least up to the open obligations.

5. Show that `general_of_upper 67` with the translated inputs has exactly the
   same hypotheses and conclusion as `Master.master67`.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional.
- Use `sorry` only for genuinely open obligations.
- Ensure compilation with Lean 4.33.1.

## Verification

- Compile the new module.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
