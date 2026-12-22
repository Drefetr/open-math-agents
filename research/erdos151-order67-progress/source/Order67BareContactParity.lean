import Order67BarePacking
import Mathlib.Algebra.Ring.Parity

/-! Parity for the bare graph induced on a finite support. -/
namespace Erdos151.Order67
open Finset SimpleGraph
variable {n : ℕ} {G : SimpleGraph (Fin n)}

open Classical in
theorem even_sum_bareContacts_self (H : Finset (Fin n)) :
    Even (∑ x ∈ H, bareContacts G H x) := by
  let B : SimpleGraph (Fin n) :=
    { Adj := fun x y => x ∈ H ∧ y ∈ H ∧ Bare G x y
      symm.symm := by
        rintro x y ⟨hx,hy,hxy⟩
        exact ⟨hy,hx,hxy.1.symm,fun ⟨z,hzy,hzx⟩ => hxy.2 ⟨z,hzx,hzy⟩⟩
      loopless.irrefl := fun _ h => G.irrefl h.2.2.1 }
  have hDeg (x : Fin n) : B.degree x = if x ∈ H then bareContacts G H x else 0 := by
    rw [←B.card_neighborFinset_eq_degree]
    by_cases hx : x ∈ H
    · rw [if_pos hx]
      have he : B.neighborFinset x = H.filter (Bare G x) := by
        ext y
        simp [B,hx]
      rw [he]
      rfl
    · rw [if_neg hx]
      have he : B.neighborFinset x = ∅ := by ext y; simp [B,hx]
      rw [he,card_empty]
  refine ⟨B.edgeFinset.card,?_⟩
  have h := B.sum_degrees_eq_twice_card_edges
  have he : (∑ x, B.degree x) = ∑ x ∈ H, bareContacts G H x := by
    simp only [hDeg,←sum_filter]
    have hf : (univ : Finset (Fin n)).filter (fun x => x ∈ H) = H := by ext x; simp
    rw [hf]
  rw [he,two_mul] at h
  exact h

#print axioms even_sum_bareContacts_self
end Erdos151.Order67
