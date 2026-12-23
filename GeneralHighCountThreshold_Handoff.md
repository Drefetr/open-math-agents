# Hand-off: Refine the high-count threshold h(n)

## Starting point

The general layer now contains:

- `GeneralN.lean`: conditional theorem skeleton with `h n = n / 2` and an
  explicit `highCount` hypothesis in `Inputs n`.
- `GeneralRecurrence.lean`, `GeneralAllowance.lean`,
  `GeneralContactEstimates.lean`: recurrence and certificate layers.
- `GeneralIntegration.lean`: general `of_upper`-style proof path.
- `GeneralSpecialization67.lean` and `GeneralHypothesisEquivalence67.lean`:
  `n = 67` specialization and hypothesis equivalence.

The order-67 proof excludes highs `33, …, 39`. The provisional threshold
`h(n) = n / 2` gives `33` at `n = 67`, matching the lower end of that range.

## Objective

Replace the provisional `h(n) = n / 2` with a better-motivated function derived
from the high-count incidence/census analysis, while preserving the
`N = 67` specialization.

## Required work

1. Inspect the order-67 high-count exclusion structure:
   - `order67_lean/master/Endpoint.lean`
   - `order67_unified_interval/by_high/H34` through `H40`
   - `order67_lean/master/Reduced*.lean`

2. Identify the incidence/census facts that force the excluded range
   `33, …, 39`:
   - active order bounds;
   - excess/debt bounds;
   - crossing-mark bounds;
   - pure-high exterior conditions.

3. Derive a formula `h(n)` such that:
   - `h(67) = 33` (or a value consistent with the excluded range);
   - the formula is justified by the incidence/census facts, not by arbitrary
     scaling;
   - the formula is monotone in the intended range.

4. Update `GeneralN.lean`:
   - replace `h n = n / 2` with the derived formula;
   - document the derivation and the `n = 67` specialization;
   - keep `Inputs n.highCount` as a hypothesis.

5. Update all affected general modules and sanity checks:
   - `GeneralSpecialization67.lean`
   - `GeneralHypothesisEquivalence67.lean`
   - checkpoint documentation.

6. If possible, prove a small lemma showing the new `h(n)` reduces to `33` at
   `n = 67`.

## Constraints

- Do not modify `order67_lean/`.
- Do not edit generated price tables.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile all affected general modules.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.

## Non-goals

- Discharging `Local`, `Lower`, or `Local28`.
- Proving the full parametric high-count exclusion.
- Replacing the order-67 circulant witness.
- Claiming an unconditional theorem.
