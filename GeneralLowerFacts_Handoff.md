# Hand-off: Generalize the `Lower.facts` theorem

## Starting point

The general layer now contains:

- `GeneralLower.lean`: parametric `Facts` structure and generalized
  `contact_inputs`.
- `GeneralAllowance.lean`, `GeneralContactEstimates.lean`,
  `GeneralColourability.lean`: fully proved parametric support layers.
- `GeneralIntegration.lean`: no `sorry`.

The order-67 proof in `order67_lean/` remains untouched. The `Lower`
hypothesis is still a parameter.

## Objective

Generalize the order-67 `facts` theorem from `order67_lean/master/Lower.lean`,
which produces a `Facts G` from `Local` and `Bad G`.

## Required work

1. Inspect `order67_lean/master/Lower.lean`, especially:
   - `structure Bad`
   - `structure Fixed`
   - `structure Facts`
   - `theorem facts`
   - `theorem fixed_facts`

2. Define a general `Bad G` and `Fixed G` mirroring the order-67 ones.

3. Generalize `facts` to produce a parametric `Facts G` from:
   - a `Local`-style hypothesis;
   - a `Bad G` hypothesis;
   - an order-floor assumption.

4. Generalize `fixed_facts` similarly.

5. Keep the `N = 67` specialization exact.

6. Update `GeneralLower.lean`, `GeneralImportSmoke.lean`, and
   `GeneralN_Checkpoint.md`.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile the updated modules.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
