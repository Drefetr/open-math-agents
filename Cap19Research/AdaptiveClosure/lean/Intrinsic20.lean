import WitnessProject

/-!
An intrinsic order floor of twenty. At order nineteen the critical
degree bound leaves only degrees eight and nine on the support. Parity
forces an eight, whose link needs a source of degree at least ten by
the existing response and survival estimates.
-/
namespace Erdos151.Adaptive
open Finset Erdos151.GeneralLower Erdos151.GeneralLower.Order27
open Erdos151.Cap18
open scoped Classical

private theorem impossible_nineteen {R : SimpleGraph (Fin 67)}
    (k : R.CliqueFree 4) (m : Minimal R) (size : order R = 19)
    (top : ∀ x ∈ sites R, R.degree x ≤ 9) : False := by
  have bound : (∑ x ∈ sites R, R.degree x) ≤ ∑ _x ∈ sites R, 9 :=
    sum_le_sum top
  rw [sum_sites, sum_const, smul_eq_mul, sites_card] at bound
  have thin : Thin R := by unfold Thin; omega
  have eight : ∃ x ∈ sites R, R.degree x = 8 := by
    by_contra! miss
    have nine (x) (hx : x ∈ sites R) : R.degree x = 9 := by
      have := Order27.minimum k m hx
      have := top x hx
      have := miss x hx
      omega
    have odd := sum_congr (s₁ := sites R) rfl nine
    rw [sum_sites, sum_const, smul_eq_mul, sites_card] at odd
    omega
  obtain ⟨x,_,dx⟩ := eight
  have response := responds67 k m (fun y hy => (top y hy).trans (by decide)) x
  have need := strong_receipt k m dx (eight_survives k m thin dx response)
  have none : sources R (R.neighborFinset x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨mem,high,_⟩ := mem_filter.mp hy
    have := top y (neighbors_in R x mem)
    omega
  rw [none,sum_empty] at need
  omega

/-- No degree cap on the host is needed. -/
theorem intrinsic20 {n : ℕ} {G Q : SimpleGraph (Fin n)}
    (h4 : G.CliqueFree 4) (w : Witness G Q) :
    20 ≤ order Q ∧ 16 ≤ exc Q := by
  obtain ⟨lo,en⟩ := project_intrinsic16 h4 w
  refine ⟨?_,en⟩
  by_contra! small
  have size : order Q = 19 := by omega
  have free : Q.CliqueFree 4 := h4.anti (fun _ _ e => (w.1 e).1)
  obtain ⟨R,⟨l⟩⟩ := WitnessCopy.exists_copy (t := 67) Q (by omega) (by omega)
  apply impossible_nineteen (l.free free) (l.minimal w.2) (l.order_eq.symm.trans size)
  intro x hx
  obtain ⟨y,xy⟩ := mem_sites.mp hx
  have deg := l.degrees (l.down xy)
  rw [l.right xy,WitnessCopy.degree_eq,WitnessCopy.degree_eq] at deg
  have := WitnessInputs.degree h4 w (l.b x)
  omega

#print axioms intrinsic20

end Erdos151.Adaptive
