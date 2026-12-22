import Order67ThirteenHighTenSelectedMateDeltaSixRangeRound4
/-! At selected deficit five, exactly one selected grade-nine high has five spokes. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_selected_delta_five_other_spokes_range_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} {w y : Fin 67}
    (hWidth : (K ∩ H).card = 5) (hw : w ∈ K ∩ H) (hw7 : spokes G H w = 7)
    (hOther : ∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 5)
    (hy : y ∈ K ∩ H) (hyw : y ≠ w) :
    5 ≤ spokes G H y ∧ spokes G H y ≤ 6 := by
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
  change (∑ x ∈ T, (7 - spokes G H x)) = 5 at hDelta
  rw [hw7] at hSplitW
  have hy9 := hOther y hy hyw
  have hyCap := hSpokes y (mem_inter.mp hy).2
  have hyNot7 : spokes G H y ≠ 7 := fun he => thirteen_ten_seven_spoke_grade_nine_impossible
    hG hNo14 hAlpha hLow hGrade (mem_inter.mp hy).2 he hy9
  constructor <;> omega

open Classical in
theorem thirteen_ten_selected_delta_five_unique_five_spoke_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} {w : Fin 67}
    (hWidth : (K ∩ H).card = 5) (hw : w ∈ K ∩ H) (hw7 : spokes G H w = 7)
    (hOther : ∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 5) :
    ∃ y ∈ (K ∩ H).erase w, spokes G H y = 5 ∧
      ∀ x ∈ ((K ∩ H).erase w).erase y, spokes G H x = 6 := by
  let T := K ∩ H
  let R := T.erase w
  have hR4 : R.card = 4 := by
    change (T.erase w).card = 4
    rw [card_erase_of_mem hw]
    change (K ∩ H).card - 1 = 4
    omega
  have hRange (x : Fin 67) (hx : x ∈ R) : 5 ≤ spokes G H x ∧ spokes G H x ≤ 6 :=
    thirteen_ten_selected_delta_five_other_spokes_range_round4 hG hNo14 hAlpha hLow hGrade hSpokes
      hWidth hw hw7 hOther hDelta (mem_of_mem_erase hx) (mem_erase.mp hx).1
  have hSplit := sum_erase_add (s := T) (f := fun x => 7 - spokes G H x) hw
  change (∑ x ∈ R, (7 - spokes G H x)) + (7 - spokes G H w) = ∑ x ∈ T, (7 - spokes G H x) at hSplit
  rw [hw7] at hSplit
  change (∑ x ∈ T, (7 - spokes G H x)) = 5 at hDelta
  have hY : ∃ y ∈ R, spokes G H y = 5 := by
    by_contra hn
    have hEach (x : Fin 67) (hx : x ∈ R) : 7 - spokes G H x = 1 := by
      have hc := hRange x hx
      have hne : spokes G H x ≠ 5 := fun he => hn ⟨x,hx,he⟩
      omega
    have hSum : (∑ x ∈ R, (7 - spokes G H x)) = 4 := by
      calc
        _ = ∑ _x ∈ R, (1 : ℕ) := sum_congr rfl hEach
        _ = 4 := by simp [hR4]
    omega
  obtain ⟨y,hy,hy5⟩ := hY
  let Q := R.erase y
  have hQ3 : Q.card = 3 := by
    change (R.erase y).card = 3
    rw [card_erase_of_mem hy,hR4]
  have hErase := sum_erase_add (s := R) (f := fun x => 7 - spokes G H x) hy
  change (∑ x ∈ Q, (7 - spokes G H x)) + (7 - spokes G H y) = ∑ x ∈ R, (7 - spokes G H x) at hErase
  have hQsum : (∑ x ∈ Q, (7 - spokes G H x)) = 3 := by rw [hy5] at hErase; omega
  have hEach (x : Fin 67) (hx : x ∈ Q) : 1 ≤ 7 - spokes G H x := by
    have hh := hRange x (mem_of_mem_erase hx)
    omega
  have hEq : (∑ x ∈ Q, (1 : ℕ)) = ∑ x ∈ Q, (7 - spokes G H x) := by simp [hQ3,hQsum]
  have hAll := (sum_eq_sum_iff_of_le hEach).mp hEq
  refine ⟨y,hy,hy5,?_⟩
  intro x hx
  have hxQ : x ∈ Q := hx
  have hh := hAll x hxQ
  omega

#print axioms thirteen_ten_selected_delta_five_other_spokes_range_round4
#print axioms thirteen_ten_selected_delta_five_unique_five_spoke_round4
end
end Erdos151.Order67.ElevenHighThirteen
