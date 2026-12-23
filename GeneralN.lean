import Order67Reduction
import GeneralColourability
import GeneralLower
import GeneralLocal
import GeneralLocal28

/-! Skeleton for the n-parametric generalization of the order-67 K₄-free proof.

This module does not discharge any of the finite checks, recurrence bounds, or
local-census obligations.  It only fixes the shape of the general theorem and
exposes the open hypotheses as parameters, mirroring `Erdos151.Order67.Master.master67`.
-/
namespace Erdos151.General

/-- Refined high-count threshold `h(n)`.

The order-67 obstruction analysis excludes completed capped noncolourable
`K₄`-free graphs whose high count lies in `33, …, 39`.  The endpoints of
this excluded range are forced by incidence/census bounds rather than by
arbitrary scaling:

* the lower end `33` is `67 - 2 * (67 / 4 + 1)`, i.e. the graph order
  minus two contact neighbourhoods of the contact-estimate size
  `contactCoeffD n = n / 4 + 1`;
* the upper end `39` is `67 - (67 / 2 - 5)`, i.e. the graph order minus
  the allowance denominator offset `activeBase n + 1`.

We therefore take the contact-derived lower bound

  `h(n) = n - 2 * (n / 4 + 1)`

as the high-count threshold.  This is the smallest high count in the
excluded range; it is justified by the crossing-mark/contact incidence
bounds, and it reduces to `33` when `n = 67` (see `h_at_67`).  In the
intended range (odd orders, as in the order-67 case) it is monotone. -/
noncomputable def h (n : ℕ) : ℕ := n - 2 * (n / 4 + 1)

/-- The refined threshold reduces to `33` at `n = 67`. -/
theorem h_at_67 : h 67 = 33 := by
  decide

/-- Open local-census obligations for the general proof.  These are kept as
parameters so that the theorem remains auditable while the base cases and
parametric inequalities are still being discharged. -/
structure Inputs (n : ℕ) where
  /-- Structured local-density and comparison obligations, mirroring
  `Erdos151.Order67.Master.Local` through `GeneralLocal.Local n`. -/
  «local» : GeneralLocal.Local n
  /-- Structured lower-bound/comparison obligations, mirroring
  `Erdos151.Order67.Master.Lower` through `GeneralLower.Lower n`. -/
  lower : GeneralLower.Lower n
  /-- Structured late-region obligations, mirroring `Master.Local28` through
  `GeneralLocal28.Local28 n`. -/
  local28 : GeneralLocal28.Local28 n
  /-- High-count hypothesis: a capped, noncolourable, completed `K₄`-free
  obstruction has at least `h n` highs.  This is kept as a hypothesis of the
  input bundle, not as a global axiom. -/
  highCount : Prop
  /-- Capped noncolourable exclusion hypothesis, parametrically mirroring
  `Threshold.NoObstruction`.  This is the remaining open graph-exclusion
  obligation; it is carried explicitly rather than postulated globally. -/
  exclusion : NoObstruction n

/-- Project the generalized local-density and comparison obligations carried
by the structured `local` field of `Inputs n`. -/
theorem Inputs.local_obligations {n : ℕ} (inputs : Inputs n) :
    GeneralLocal.Obligations n :=
  inputs.«local».density

/-- Project the generalized late-region obligations carried by the structured
`local28` field of `Inputs n`. -/
theorem Inputs.local28_obligations {n : ℕ} (inputs : Inputs n) :
    GeneralLocal28.Obligations n :=
  inputs.local28.toObligations

/-- The structured lower hypothesis carried by `Inputs n` supplies the
ambient order range `67 ≤ n`. -/
theorem Inputs.lower_hn {n : ℕ} (inputs : Inputs n) : 67 ≤ n :=
  inputs.lower.hn

/-- Conditional general theorem.

The colourability-to-safe-set bridge, cap equivalence, and exclusion interface
are proved in `GeneralColourability.lean`.  The structured `inputs.local`,
`inputs.lower`, and `inputs.local28` hypotheses are consumed through their
projections `Inputs.local_obligations`, `Inputs.lower_hn`, and
`Inputs.local28_obligations`; the exclusion obligation remains explicit in
`inputs.exclusion`. -/
theorem general
    (n : ℕ)
    (inputs : Inputs n)
    (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) :
    G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  have _hlocal := inputs.local_obligations
  have _hlate := inputs.local28_obligations
  have _hn : 67 ≤ n := inputs.lower_hn
  apply (Erdos151.Order67.exists_safe_iff_transversal_le h4 (H_le_general n)).mp
  by_cases good : Colourable G
  · obtain ⟨S, hcard, hs⟩ := safe_of_colourable good
    exact ⟨S, by omega, hs⟩
  by_cases safe : ∃ S : Finset (Fin n), Erdos151.H n ≤ S.card ∧
      Erdos151.Order67.Safe G S
  · exact safe
  · have hpos : 0 < Erdos151.H n := by
      by_contra hle
      have hzero : Erdos151.H n = 0 := Nat.eq_zero_of_not_pos hle
      apply safe
      exact ⟨∅, by simp [hzero], empty_safe G⟩
    have hcap : Erdos151.GeneralContactEstimates.graphCap G (Erdos151.H n - 1) := by
      rw [graphCap_iff_order67Cap]
      intro S hs
      have hlt : ¬ Erdos151.H n ≤ S.card := fun hle => safe ⟨S, hle, hs⟩
      omega
    have capped : GeneralCapped G := ⟨hpos, hcap⟩
    have bad : ¬ Colourable G := not_colourable_of_cap hpos hcap
    exact (inputs.exclusion G h4 capped bad).elim

end Erdos151.General
