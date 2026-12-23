# Hand-off: Generalize `Lower.contact_inputs`

## Starting point

The general layer now contains:

- fully proved parametric allowance and contact estimates;
- a conditional general theorem with no `sorry`;
- verified `n = 67` specialization and hypothesis equivalence.

The order-67 proof in `order67_lean/` remains untouched. The open
hypotheses `Local`, `Lower`, and `Local28` are still parameters.

## Objective

Begin discharging the `Lower` hypothesis by generalizing the
`contact_inputs` theorem from `order67_lean/master/Lower.lean`.

## Required work

1. Inspect `order67_lean/master/Lower.lean`, especially:
   - `structure Facts`
   - `theorem facts`
   - `theorem contact_inputs`
   - `structure Retained`
   - `theorem trimming`

2. Define a general `Facts` structure for `n` vertices, mirroring the
   order-67 one but with parameters for:
   - order floor;
   - support size;
   - excess bound;
   - rank bound.

3. Generalize `contact_inputs` to show that a retained link assignment pays
   every contact row on a completed graph, using the already-parametric
   contact estimates.

4. Keep the `n = 67` specialization exact.

5. Update `GeneralN_Checkpoint.md`.

## Constraints

- Do not modify `order67_lean/`.
- Keep the proof conditional and auditable.
- Use `sorry` only for genuinely open obligations.
- Ensure all modules compile with Lean 4.33.1.
- Keep axiom reports limited to `propext`, `Classical.choice`, and `Quot.sound`.

## Verification

- Compile the new general module.
- Run an import smoke test.
- Update `GeneralN_Checkpoint.md`.
