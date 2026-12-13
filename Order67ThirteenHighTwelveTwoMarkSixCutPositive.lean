import Order67BarePacking

/-! Ten crossing edges leave no further exceptional vertex if a selected high is isolated. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical

theorem two_mark_six_cut_selected_degrees_positive {G : SimpleGraph (Fin 67)}
    {H U S : Finset (Fin 67)} (hUH : U ⊆ H) (hSU : S ⊆ U) (hU : U.card=11) (hS : S.card=6)
    (hD : ∀ y ∈ U, bareContacts G H y ≤ 2)
    (hO : ∀ z ∈ U \ S, 2 ≤ bareContacts G S z)
    (hIso : ∀ x ∈ U, bareContacts G H x=0 → ∃ y ∈ U.erase x, bareContacts G H y ≠ 2) :
    ∀ x ∈ S, 1 ≤ bareContacts G H x := by
  let O := U \ S
  let d := bareContacts G H
  have ho : O.card=5 := by change (U \ S).card=5; rw [card_sdiff_of_subset hSU,hU,hS]
  have hOL (y : Fin 67) (hy : y ∈ O) : d y=2 := by
    have hUpper := hD y (mem_sdiff.mp hy).1
    have hLower := (hO y hy).trans (card_le_card (filter_subset_filter (Bare G y) (hSU.trans hUH)))
    exact hUpper.antisymm hLower
  have hTotal := sum_le_sum hO
  change (∑ _y ∈ O,2) ≤ ∑ y ∈ O,bareContacts G S y at hTotal
  rw [sum_const,smul_eq_mul,ho,sum_bareContacts_comm] at hTotal
  have hRows := sum_le_sum (s := S) (fun y _ =>
    (card_le_card (filter_subset_filter (Bare G y) ((sdiff_subset : O ⊆ U).trans hUH)) :
      bareContacts G O y ≤ d y))
  change (∑ y ∈ S,bareContacts G O y) ≤ ∑ y ∈ S,d y at hRows
  intro x hx
  by_contra! hZero
  change d x < 1 at hZero
  have hx0 : d x=0 := by omega
  obtain ⟨z,hz,hzBad⟩ := hIso x (hSU hx) hx0
  by_cases hzS : z ∈ S
  · have hL : (S.erase x).card=5 := by rw [card_erase_of_mem hx,hS]
    have hErase := sum_erase_add S d hx
    rw [hx0,add_zero] at hErase
    have hLe (v : Fin 67) (hv : v ∈ S.erase x) : d v ≤ 2 := hD v (hSU (mem_erase.mp hv).2)
    have hEq : (∑ y ∈ S.erase x,d y) = ∑ _ ∈ S.erase x,(2 : ℕ) := by
      have hBound := sum_le_sum hLe
      rw [sum_const,smul_eq_mul,hL] at hBound ⊢
      omega
    exact hzBad ((sum_eq_sum_iff_of_le hLe).mp hEq z (mem_erase.mpr ⟨(mem_erase.mp hz).1,hzS⟩))
  · exact hzBad (hOL z (mem_sdiff.mpr ⟨(mem_erase.mp hz).2,hzS⟩))

#print axioms two_mark_six_cut_selected_degrees_positive
end Erdos151.Order67.AfterIsolation
