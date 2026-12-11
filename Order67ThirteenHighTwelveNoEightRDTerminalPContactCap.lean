import Order67ThirteenHighTwelveNoEightRDTerminalSupportCap

/-! A retained R touching a P leaves at most three selected A contacts across two P. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem r_d_terminal_selected_p_contacts_at_most_three
    {G : SimpleGraph (Fin 67)} {C Np Nr : Finset (Fin 67)} {p r q : Fin 67}
    (hqC : q ∈ C) (hqNp : q ∉ Np) (hqNr : q ∉ Nr)
    (hNp : ∀ x ∈ Np, Bare G p x) (hNr : ∀ x ∈ Nr, Bare G r x)
    (hpCap : bareContacts G C p ≤ 2) (hrCap : bareContacts G C r ≤ 2)
    (hTouch : Bare G p q ∨ Bare G r q) :
    (C ∩ Np).card + (C ∩ Nr).card ≤ 3 := by
  have hGeneral (u : Fin 67) (N : Finset (Fin 67)) (hN : ∀ x ∈ N, Bare G u x) :
      (C ∩ N).card ≤ bareContacts G C u := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp hx).1, hN x (mem_inter.mp hx).2⟩
  have hTouchBound (u : Fin 67) (N : Finset (Fin 67)) (hqN : q ∉ N)
      (hN : ∀ x ∈ N, Bare G u x) (huq : Bare G u q) :
      (C ∩ N).card + 1 ≤ bareContacts G C u := by
    have hqNot : q ∉ C ∩ N := by simp [hqN]
    have hSub : insert q (C ∩ N) ⊆ C.filter (Bare G u) := by
      apply insert_subset (mem_filter.mpr ⟨hqC,huq⟩)
      intro x hx
      exact mem_filter.mpr ⟨(mem_inter.mp hx).1, hN x (mem_inter.mp hx).2⟩
    have hc := card_le_card hSub
    rw [card_insert_of_notMem hqNot] at hc
    change (C ∩ N).card + 1 ≤ bareContacts G C u at hc
    omega
  have hp := hGeneral p Np hNp
  have hr := hGeneral r Nr hNr
  rcases hTouch with he | he
  . have h := hTouchBound p Np hqNp hNp he; omega
  . have h := hTouchBound r Nr hqNr hNr he; omega

#print axioms r_d_terminal_selected_p_contacts_at_most_three
end Erdos151.Order67
