import Order67ThirteenHighTwelveNoEightTwoDTerminalSupportCap

/-! Two retained D-to-P edges leave at most two selected A contacts across both P. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem two_d_two_p_selected_a_contact_cap
    {G : SimpleGraph (Fin 67)} {C Np Nr : Finset (Fin 67)} {p r q s : Fin 67}
    (hqC : q ∈ C) (hsC : s ∈ C)
    (hqNp : q ∉ Np) (hsNp : s ∉ Np) (hqNr : q ∉ Nr) (hsNr : s ∉ Nr)
    (hNp : ∀ x ∈ Np, Bare G p x) (hNr : ∀ x ∈ Nr, Bare G r x)
    (hpCap : bareContacts G C p ≤ 2) (hrCap : bareContacts G C r ≤ 2)
    (hEdges : 2 ≤ bareContacts G {q,s} p + bareContacts G {q,s} r) :
    (C ∩ Np).card + (C ∩ Nr).card ≤ 2 := by
  let D : Finset (Fin 67) := {q,s}
  have hDsub : D ⊆ C := by
    intro x hx
    simp only [D, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    . exact hqC
    . exact hsC
  have hOne (u : Fin 67) (N : Finset (Fin 67))
      (hqN : q ∉ N) (hsN : s ∉ N) (hN : ∀ x ∈ N, Bare G u x) :
      (C ∩ N).card + bareContacts G D u ≤ bareContacts G C u := by
    let X := C ∩ N
    let Y := D.filter (Bare G u)
    have hDisj : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hxN := (mem_inter.mp hx).2
      have hxD := (mem_filter.mp hy).1
      simp only [D, mem_insert, mem_singleton] at hxD
      rcases hxD with rfl | rfl
      . exact hqN hxN
      . exact hsN hxN
    have hSub : X ∪ Y ⊆ C.filter (Bare G u) := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      . exact mem_filter.mpr ⟨(mem_inter.mp hx).1, hN x (mem_inter.mp hx).2⟩
      . exact mem_filter.mpr ⟨hDsub (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    have hc := card_le_card hSub
    rw [card_union_of_disjoint hDisj] at hc
    exact hc
  have hp := hOne p Np hqNp hsNp hNp
  have hr := hOne r Nr hqNr hsNr hNr
  change 2 ≤ bareContacts G D p + bareContacts G D r at hEdges
  omega

#print axioms two_d_two_p_selected_a_contact_cap
end Erdos151.Order67
