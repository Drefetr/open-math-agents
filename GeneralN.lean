import Order67Reduction
import GeneralColourability
import GeneralNoObstruction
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

The safe-set cap is the actual Ramsey cap `H n - 1`.  The contact-debt
offset from this cap is `(H n - 1) + 4 = H n + 3`, giving the two-contact
lower bound

  `h(n) = n - 2 * ((H n - 1) + 4)`.

This replaces the earlier `n / 4`-based surrogate: it is derived from the
same cap that fixes the high-degree threshold `H n - 8`, and when
`H 67 = 14` it reduces to `67 - 2 * 17 = 33`, the lower end of the excluded
order-67 range (see `h_at_67`). -/
noncomputable def h (n : ℕ) : ℕ := Erdos151.GeneralContactEstimates.highCountThreshold n

/-- The refined threshold reduces to `33` at `n = 67` when `H 67 = 14`. -/
theorem h_at_67 (hH : Erdos151.H 67 = 14) : h 67 = 33 := by
  unfold h Erdos151.GeneralContactEstimates.highCountThreshold
    Erdos151.GeneralContactEstimates.safeSetCap
  omega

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
  obstruction has at least `h n = highCountThreshold n` highs, where high
  vertices are measured against the safe-cap-derived degree threshold
  `Erdos151.GeneralContactEstimates.highDegreeThreshold n = H n - 8`.
  This is kept as a hypothesis of the input bundle, not as a global axiom. -/
  highCount : Prop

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

/-- The capped noncolourable exclusion is derived from the structured
`local`, `lower`, and `local28` fields through the parametric reduction and
core-reduction theorem in `GeneralNoObstruction.lean`. -/
theorem Inputs.noObstruction {n : ℕ} (inputs : Inputs n) : NoObstruction n :=
  Erdos151.GeneralNoObstruction.coreReduced n inputs.«local» inputs.lower
    inputs.local28

/-- Conditional general theorem.

The colourability-to-safe-set bridge, cap equivalence, and exclusion interface
are proved in `GeneralColourability.lean`.  The structured `inputs.local`,
`inputs.lower`, and `inputs.local28` hypotheses are consumed through their
projections `Inputs.local_obligations`, `Inputs.lower_hn`, and
`Inputs.local28_obligations`; the exclusion obligation is derived from them by
`Inputs.noObstruction`. -/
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
    exact (inputs.noObstruction G h4 capped bad).elim

end Erdos151.General
