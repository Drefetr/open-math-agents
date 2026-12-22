import Order67ThirteenHighTwelveNoEightLowTenSixAHighRow

/-! Four two-valent A highs use all their high links on four saturated recipients. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_four_a_saturated_crossing_no_extra
    {G : SimpleGraph (Fin 67)} {H X O : Finset (Fin 67)} {v x : Fin 67}
    (hX4 : X.card = 4) (hO4 : O.card = 4) (hOH : O ⊆ H)
    (hvH : v ∈ H) (hvO : v ∉ O) (hxX : x ∈ X)
    (hType : ∀ z ∈ X, bareDegree G z = 9 ∧ spokes G H z = 7)
    (hCross : ∀ z ∈ O, bareContacts G X z = 2) : ¬ Bare G x v := by
  intro hxv
  have hRow2 : ∀ z ∈ X, bareContacts G H z = 2 := by
    intro z hz
    have ht := hType z hz
    have hc := (bare_row_cut (G := G) (H := H) z).1
    have he : bareContacts G H z = (bareRow G z ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext q
      simp only [mem_filter, mem_inter, mem_univ, true_and]
      tauto
    omega
  have hEach : ∀ z ∈ X.erase x, bareContacts G O z ≤ 2 := by
    intro z hz
    have hSub := card_le_card (filter_subset_filter (Bare G z) hOH)
    change bareContacts G O z ≤ bareContacts G H z at hSub
    have hc := hRow2 z (mem_of_mem_erase hz)
    omega
  have hOthers := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, card_erase_of_mem hxX, hX4] at hOthers
  have hvNot : v ∉ O.filter (Bare G x) := fun hv => hvO (mem_filter.mp hv).1
  have hInsert : insert v (O.filter (Bare G x)) ⊆ H.filter (Bare G x) := by
    intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | hz
    . exact mem_filter.mpr ⟨ hvH, hxv ⟩
    . exact mem_filter.mpr ⟨ hOH (mem_filter.mp hz).1, (mem_filter.mp hz).2 ⟩
  have hCard := card_le_card hInsert
  rw [card_insert_of_notMem hvNot] at hCard
  change bareContacts G O x + 1 ≤ bareContacts G H x at hCard
  have hxRow := hRow2 x hxX
  have hSplit := sum_erase_add X (fun z => bareContacts G O z) hxX
  have hUpper : (∑ z ∈ X, bareContacts G O z) ≤ 7 := by omega
  have hLower : (∑ z ∈ O, bareContacts G X z) = 8 := by
    calc
      _ = ∑ _z ∈ O, (2 : Nat) := sum_congr rfl hCross
      _ = 8 := by simp [hO4]
  rw [sum_bareContacts_comm O X] at hLower
  omega

#print axioms rank_twelve_four_a_saturated_crossing_no_extra
end Erdos151.Order67
