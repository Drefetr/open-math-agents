# Hand-off: Generalize `through32` and `lower33`

## Starting point

The general layer now contains:

- `GeneralLower.lean`: parametric `Facts`, `Bad`, `Fixed`, `Local`, and
  generalized `facts` / `fixed_facts`.
- Fully proved parametric allowance, contact, colourability, and exclusion
  support layers.

The order-67 proof in `order67_lean/` remains untouched. The `Lower`
hypothesis is still a parameter.

## Objective

Generalize the main exclusion theorems `through32` and `lower33` from
`order67_lean/master/Lower.lean`.

## Required work

1. Inspect `order67_lean/master/Lower.lean`, especially:
   - `through26`, `through27`, `through28`, `through29`, `through30`,
     `through31`, `through32`
   - `lower33`
   - `fixed`, `fixed_facts`, `pair26_27`, `ceiling32`

2. Generalize `through32` so that a `Fixed G` with high count through 32
   yields a contradiction, using the parametric `Facts`, contact estimates,
   and allowance recurrence.

3. Generalize `lower33` so that a `Bad G` with at least 26 highs has at
   least 33 highs.

4. Keep the `N = 67` specialization exact.

5. Update `GeneralLower.lean`, `GeneralImportSmoke.lean`, and
   `GeneralN_Checkpoint.md`.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and
  `Quot.sound`.

## Verification

- Compile the updated modules.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
