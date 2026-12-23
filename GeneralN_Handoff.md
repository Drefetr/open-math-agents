# Hand-off: Progress the n-parametric general theorem

## Starting point

- New skeleton: `GeneralN.lean`
- It defines `Erdos151.General.h : ℕ → ℕ` (placeholder threshold) and `Inputs n` bundling `local`, `lower`, `local28`.
- It states `general n inputs G h4 : G.cliqueTransversalNumber ≤ n - Erdos151.H n`, currently proved by `sorry`.

Do not modify or destabilize the verified order-67 closure in `order67_lean/`. Work in the new general layer.

## Immediate objectives

1. Replace the placeholder `h` with a documented intended threshold function, even if only a provisional formula. Record its order-67 specialization and why it matches the excluded range `33, …, 39`.

2. Make the high-count hypothesis explicit. The order-67 proof excludes highs `33, …, 39`. In the general proof, express this as: a capped, noncolourable, completed K₄-free obstruction has at least `h(n)` highs. Add this as a field or parameter of `Inputs n`, not as a global axiom.

3. Introduce a general deletion-recurrence interface:
   - State variables: active order `t`, excess `e`, debt `D`, high count `h`.
   - A deletion step changes `(t, e, D)` by at least a fixed amount depending on `n`.
   - A potential (for example `D - b(n)` or a weighted mass) is monotone.
   - Base cases are small active orders, expressed as functions of `n`.

4. Generalize `Allowance`-style bounds:
   - Start from `order67_lean/master/Allowance.lean`.
   - Replace constants such as `27`, `18`, `8`, `107`, `57`, and `215` with functions of `n`.
   - Keep the recursive structure, but make the checked range parametric: `0 ≤ g ≤ G(n)` and `n` in the intended range.
   - Prefer proving closed-form or parametric inequalities once, then instantiating for each `n`, rather than enumerating thousands of pairs.

5. Generalize contact estimates:
   - Start from inequalities such as `26*X + 17*D ≤ 2856`.
   - Derive `n`-dependent versions from the same incidence identities.
   - Solve the resulting linear programs and expose the bounds as parameters or lemmas.

6. Keep the proof conditional:
   - Preserve `Local`, `Lower`, and `Local28`-style hypotheses.
   - Do not attempt to discharge the local-census obligations in this pass.
   - The final theorem should still be applicable as `general n inputs G h4`.

## Constraints

- No new axioms except possibly a clearly documented placeholder function.
- No placeholders in finished lemmas; `sorry` is acceptable only in the skeleton and explicitly marked open obligations.
- Do not edit generated price tables or historical order-67 modules.
- Every new declaration should compile under the pinned Lean 4.33.1 toolchain when possible.
- Keep `#print axioms` reports limited to `propext`, `Classical.choice`, and `Quot.sound` for any completed declaration.

## Suggested first deliverable

A small module, e.g. `GeneralRecurrence.lean`, containing:

- definitions of the state variables and potential;
- a theorem stating that if the potential decreases by enough at every deletion step, then after at most `k(n)` deletions one reaches a colourable remainder;
- base-case assumptions for small active orders;
- no attempt to instantiate the order-67 finite checks.

## Verification

- Add a focused check analogous to `order67_lean/master/check.py` only after the recurrence interface compiles.
- For now, manual Lean compilation of the new general modules is sufficient.
- Record any remaining hypotheses in a checkpoint note.

## Non-goals for this pass

- Discharging `Local`, `Lower`, or `Local28`.
- Proving the full n-dependent finite certificate checks.
- Replacing the order-67 circulant witness with a general Ramsey construction.
- Claiming the unconditional theorem.
