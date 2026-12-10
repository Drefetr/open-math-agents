import Order67ThirteenHighTenSixSpokeShortage
import Order67ThirteenHighTenSevenGradeEightSlots

/-!
# Rank-ten seven-spoke continuation: checked first-stage profiles

The manuscript's next case after eliminating `(9,6)` vertices starts from a
seven-spoke high.  This module exports the immediate consequences needed by its
ten-set and private-slot split.
-/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- When there are at least three seven-spoke highs, a degree-nine high has at
most five low spokes.  The six-spoke case is the completed `(9,6)` exclusion;
the seven-spoke case is the grade-nine exclusion. -/
theorem thirteen_ten_mge3_grade_nine_spokes_le_five
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hmLower : 3 ≤ (H.filter (fun x => spokes G H x = 7)).card)
    {x : Fin 67} (hx : x ∈ H) (hxb : bareDegree G x = 9) :
    spokes G H x ≤ 5 := by
  have hSpokes : spokes G H x ≤ 7 :=
    ten_spokes_le_seven_of_thirteen_highs hG hNo14 hAlpha hLow hH hx
  by_contra h
  have hc6or7 : spokes G H x = 6 ∨ spokes G H x = 7 := by omega
  rcases hc6or7 with hc6 | hc7
  · exact thirteen_ten_six_spoke_root_impossible_of_m_ge_three
      hG hNo14 hAlpha hLow hB hH hx hxb hc6 hmLower
  · exact thirteen_ten_seven_spoke_grade_nine_impossible
      hG hNo14 hAlpha hLow hB hx hc7 hxb

#print axioms thirteen_ten_mge3_grade_nine_spokes_le_five

open Classical in
/-- A maximum ten-set retaining six low bare neighbors of any high has at
least five selected highs. -/
theorem thirteen_ten_six_low_contacts_force_width_five
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {v : Fin 67} {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hvJ : v ∉ J) (hKeep : 6 ≤ bareContacts G J v) :
    5 ≤ (J ∩ H).card := by
  by_contra hWidth
  have hWidth' : (J ∩ H).card ≤ 4 := by omega
  exact thirteen_ten_ten_impossible hG hNo14 hAlpha hLow hB hJ hJ10 hvJ hWidth' hKeep

#print axioms thirteen_ten_six_low_contacts_force_width_five

open Classical in
/-- In a sum-44 width-five row containing its unique selected seven-spoke high,
all four other selected highs have at most five low spokes when `m≥3`; hence
the selected seven-spoke deficit is at least eight. -/
theorem thirteen_ten_mge3_sum44_selected_delta_ge_eight
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hmLower : 3 ≤ (H.filter (fun x => spokes G H x = 7)).card)
    {K : Finset (Fin 67)} (hWidth : (K ∩ H).card = 5)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7) :
    8 ≤ ∑ x ∈ K ∩ H, (7 - spokes G H x) := by
  have hSevenB : ∀ x ∈ K ∩ H, spokes G H x = 7 → bareDegree G x ≤ 8 := by
    intro x hx hx7
    exact thirteen_ten_seven_spoke_grade_le_eight
      hG hNo14 hAlpha hLow hB (mem_inter.mp hx).2 hx7
  obtain ⟨w, hw, hw7, hwb, hOther, hOnly⟩ :=
    thirteen_ten_six_spoke_sum44_selected_profile hWidth hB hSevenB hSum hSelected
  have hEach : ∀ x ∈ (K ∩ H).erase w, 2 ≤ 7 - spokes G H x := by
    intro x hx
    have hxKH := mem_of_mem_erase hx
    have hxw := ne_of_mem_erase hx
    have hxb9 := hOther x hxKH hxw
    have hxc5 := thirteen_ten_mge3_grade_nine_spokes_le_five
      hG hNo14 hAlpha hLow hB hH hmLower (mem_inter.mp hxKH).2 hxb9
    omega
  have hrest : 8 ≤ ∑ x ∈ (K ∩ H).erase w, (7 - spokes G H x) := by
    have hs := Finset.sum_le_sum (s := (K ∩ H).erase w) hEach
    have hcard : ((K ∩ H).erase w).card = 4 := by
      simp [card_erase_of_mem hw, hWidth]
    simpa [Finset.sum_const, smul_eq_mul, hcard] using hs
  have hsplit := Finset.sum_erase_add (K ∩ H) (fun x => 7 - spokes G H x) hw
  have hwterm : 7 - spokes G H w = 0 := by rw [hw7]
  rw [← hsplit, hwterm] at hrest
  omega

#print axioms thirteen_ten_mge3_sum44_selected_delta_ge_eight

end

end Erdos151.Order67.ElevenHighThirteen
