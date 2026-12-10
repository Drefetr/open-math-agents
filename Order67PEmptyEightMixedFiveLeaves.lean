import Order67PEmptyEightMixedIsolates

/-! The discarded-spoke obstruction when there are five single leaves. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph

open Classical in
theorem five_leaves_discarded_spoke_obstruction
    {G : SimpleGraph (Fin 67)} {L A : Finset (Fin 67)} (hL : L.card = 5)
    (hTerminal : ∀ u ∈ L, ∃ S : Finset (Fin 67),
      L.erase u ⊆ S ∧ ∀ y ∈ A, bareContacts G S y ≤ 2)
    (hDiscard : ∀ u ∈ L, ∃ D : Finset (Fin 67), D ⊆ A ∧ D.card ≤ 3 ∧
      (∀ y ∈ D, Bare G y u) ∧ ∀ x ∈ L.erase u, 0 < bareContacts G D x) : False := by
  have hGlobal (y : Fin 67) (hy : y ∈ A) : bareContacts G L y ≤ 2 := by
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < L.card)
    obtain ⟨S,hLS,hS⟩ := hTerminal u hu
    have hSub : (L.filter (Bare G y)).erase u ⊆ S.filter (Bare G y) := by
      intro x hx
      obtain ⟨hne,hxF⟩ := mem_erase.mp hx
      obtain ⟨hxL,hyx⟩ := mem_filter.mp hxF
      exact mem_filter.mpr ⟨hLS (mem_erase.mpr ⟨hne,hxL⟩),hyx⟩
    have hle := (card_le_card hSub).trans (hS y hy)
    have hThree : (L.filter (Bare G y)).card ≤ 3 := by
      by_cases huF : u ∈ L.filter (Bare G y)
      · have := card_erase_add_one huF
        omega
      · rw [erase_eq_of_notMem huF] at hle
        omega
    have hRem : (L \ L.filter (Bare G y)).Nonempty := by
      apply card_pos.mp
      have h := card_sdiff_add_card_eq_card (filter_subset (Bare G y) L)
      omega
    obtain ⟨w,hw⟩ := hRem
    obtain ⟨hwL,hwF⟩ := mem_sdiff.mp hw
    obtain ⟨T,hLT,hT⟩ := hTerminal w hwL
    have hSubT : L.filter (Bare G y) ⊆ T.filter (Bare G y) := by
      intro x hx
      obtain ⟨hxL,hyx⟩ := mem_filter.mp hx
      have hne : x ≠ w := fun h => hwF (h ▸ hx)
      exact mem_filter.mpr ⟨hLT (mem_erase.mpr ⟨hne,hxL⟩),hyx⟩
    exact (card_le_card hSubT).trans (hT y hy)
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < L.card)
  obtain ⟨D,hDA,hD,huD,hMeet⟩ := hDiscard u hu
  have hFour : (L.erase u).card = 4 := by rw [card_erase_of_mem hu,hL]
  have hEach (y : Fin 67) (hy : y ∈ D) : bareContacts G (L.erase u) y ≤ 1 := by
    have hSub : insert u ((L.erase u).filter (Bare G y)) ⊆ L.filter (Bare G y) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hu,huD y hy⟩
      · obtain ⟨hxL,hyx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(mem_erase.mp hxL).2,hyx⟩
    have hle := (card_le_card hSub).trans (hGlobal y (hDA hy))
    rw [card_insert_of_notMem (fun h =>
      (mem_erase.mp (mem_filter.mp h).1).1 rfl)] at hle
    change bareContacts G (L.erase u) y + 1 ≤ 2 at hle
    omega
  have hLow : (∑ _ ∈ L.erase u, (1 : ℕ)) ≤ ∑ x ∈ L.erase u, bareContacts G D x := by
    apply sum_le_sum
    intro x hx
    exact hMeet x hx
  rw [sum_const,smul_eq_mul,mul_one,hFour,sum_bareContacts_comm] at hLow
  have hHigh := sum_le_sum hEach
  rw [sum_const,smul_eq_mul,mul_one] at hHigh
  omega

#print axioms five_leaves_discarded_spoke_obstruction

end Erdos151.Order67.ThirteenHighThirteen
