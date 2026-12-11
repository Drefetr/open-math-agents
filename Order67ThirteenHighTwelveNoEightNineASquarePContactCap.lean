import Order67ThirteenHighTwelveNoEightNineAExteriorSquareSupport

/-! Two-contact caps limit selected A neighbors of an exterior P. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem nine_a_square_p_contact_cap
    {G : SimpleGraph (Fin 67)} {C N : Finset (Fin 67)} {p q s : Fin 67}
    (hqC : q ∈ C) (hqp : Bare G p q) (hsp : Bare G p s) (hqs : q ≠ s)
    (hqN : q ∉ N) (hsN : s ∉ N)
    (hN : ∀ x ∈ N, Bare G p x) (hCap : bareContacts G C p ≤ 2) :
    (C ∩ N).card ≤ 1 ∧ (s ∈ C → (C ∩ N).card = 0) := by
  let R := C.filter (Bare G p)
  let D := C ∩ N
  have hqR : q ∈ R := mem_filter.mpr ⟨hqC, hqp⟩
  have hqD : q ∉ D := by simp [D, hqN]
  have hsD : s ∉ D := by simp [D, hsN]
  have hDsub : D ⊆ R := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp hx).1, hN x (mem_inter.mp hx).2⟩
  have hSub : insert q D ⊆ R := insert_subset hqR hDsub
  have hc := card_le_card hSub
  rw [card_insert_of_notMem hqD] at hc
  change R.card ≤ 2 at hCap
  constructor
  . change D.card ≤ 1
    omega
  . intro hsC
    have hsR : s ∈ R := mem_filter.mpr ⟨hsC, hsp⟩
    have hqsD : q ∉ insert s D := by simp [hqD, hqs]
    have hSub2 : insert q (insert s D) ⊆ R := insert_subset hqR (insert_subset hsR hDsub)
    have hc2 := card_le_card hSub2
    rw [card_insert_of_notMem hqsD, card_insert_of_notMem hsD] at hc2
    change D.card = 0
    omega

#print axioms nine_a_square_p_contact_cap
end Erdos151.Order67
