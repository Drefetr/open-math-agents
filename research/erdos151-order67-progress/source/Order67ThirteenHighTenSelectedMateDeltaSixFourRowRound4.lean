import Order67ThirteenHighTenSelectedMateDeltaSixRound4
/-! A selected grade-nine high has four to six low spokes at total deficit six. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_selected_delta_six_four_spoke_residual_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} {w y : Fin 67}
    (hWidth : (K ∩ H).card = 5) (hw : w ∈ K ∩ H) (hw7 : spokes G H w = 7)
    (hOther : ∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 6)
    (hy : y ∈ K ∩ H) (hyw : y ≠ w) :
    4 ≤ spokes G H y ∧ spokes G H y ≤ 6 ∧
      (spokes G H y = 4 → ∀ x ∈ ((K ∩ H).erase w).erase y, spokes G H x = 6) := by
  let T := K ∩ H
  let R := (T.erase w).erase y
  have hyTw : y ∈ T.erase w := mem_erase.mpr ⟨hyw,hy⟩
  have hTw4 : (T.erase w).card = 4 := by
    rw [card_erase_of_mem hw]
    change (K ∩ H).card - 1 = 4
    omega
  have hR3 : R.card = 3 := by
    change ((T.erase w).erase y).card = 3
    rw [card_erase_of_mem hyTw,hTw4]
  have hEach (x : Fin 67) (hx : x ∈ R) : 1 ≤ 7 - spokes G H x := by
    have hxTw := mem_of_mem_erase hx
    have hxT := mem_of_mem_erase hxTw
    have hxw := (mem_erase.mp hxTw).1
    have hx9 := hOther x hxT hxw
    have hxH := (mem_inter.mp hxT).2
    have hc := hSpokes x hxH
    have hn : spokes G H x ≠ 7 := fun he => thirteen_ten_seven_spoke_grade_nine_impossible
      hG hNo14 hAlpha hLow hGrade hxH he hx9
    omega
  have hSumR := sum_le_sum (s := R) (f := fun _ => (1 : ℕ)) hEach
  simp [hR3] at hSumR
  have hSplitW := sum_erase_add (s := T) (f := fun x => 7 - spokes G H x) hw
  have hSplitY := sum_erase_add (s := T.erase w) (f := fun x => 7 - spokes G H x) hyTw
  change (∑ x ∈ R, (7 - spokes G H x)) + (7 - spokes G H y) = ∑ x ∈ T.erase w, (7 - spokes G H x) at hSplitY
  change (∑ x ∈ T, (7 - spokes G H x)) = 6 at hDelta
  rw [hw7] at hSplitW
  have hy9 := hOther y hy hyw
  have hyCap := hSpokes y (mem_inter.mp hy).2
  have hyNot7 : spokes G H y ≠ 7 := fun he => thirteen_ten_seven_spoke_grade_nine_impossible
    hG hNo14 hAlpha hLow hGrade (mem_inter.mp hy).2 he hy9
  refine ⟨by omega,by omega,?_⟩
  intro hy4 x hx
  have hRsum : (∑ z ∈ R, (7 - spokes G H z)) = 3 := by omega
  have hEq : (∑ z ∈ R, (1 : ℕ)) = ∑ z ∈ R, (7 - spokes G H z) := by
    simp [hR3,hRsum]
  have hAll := (sum_eq_sum_iff_of_le hEach).mp hEq
  have hxR : x ∈ R := hx
  have hxDef := hAll x hxR
  omega
#print axioms thirteen_ten_selected_delta_six_four_spoke_residual_round4
end
end Erdos151.Order67.ElevenHighThirteen
