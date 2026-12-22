import Order67PEmptyFiveIsolatedAllNines

/-! Grade and raw budgets for the surviving isolated five-hub profiles. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_five_isolated_low_grade
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {x : Fin 67} (hx : x ∈ H) :
    (spokes G H x = 8 → bareDegree G x = 8) ∧
    (spokes G H x ≠ 8 → bareDegree G x ≤ 8 + (7 - spokes G H x)) := by
  constructor
  · intro hx8
    have hCut0 : bareContacts G H x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hIso x hx hx8 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
    obtain ⟨_,he⟩ := bare_row_cut (G := G) (H := H) x
    omega
  · intro hx8
    have hCap := noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hx
    have hS := hSpokes x hx
    have hNoMixed (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8)
        (w : Fin 67) (hw : w ∈ H) (_hw8 : spokes G H w ≠ 8) : ¬ Bare G v w :=
      fun h => hIso v hv hv8 w hw h.1
    by_contra h
    have hAlt : spokes G H x = 7 ∨ (spokes G H x = 6 ∧ bareDegree G x = 10) := by omega
    rcases hAlt with h7 | ⟨h6,h10⟩
    · have hb : bareDegree G x = 9 ∨ bareDegree G x = 10 := by omega
      rcases hb with h9 | h10
      · exact noP_five_isolated_no_nine_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hx h7 h9
      · exact noP_five_no_mixed_no_ten_seven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hx h7 h10
    · exact noP_five_isolated_no_ten_six hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hx h6 h10

open Classical in
theorem noP_five_isolated_low_raw
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hU : ∀ x ∈ H, spokes G H x = 8 → bareDegree G x = 8)
    (hGrade : ∀ x ∈ H, spokes G H x ≠ 8 → bareDegree G x ≤ 8 + (7 - spokes G H x))
    (hCap : ∀ x ∈ H, bareDegree G x ≤ 10) :
    let U := H.filter fun y => spokes G H y = 8
    let S := J ∩ H
    let T := J ∩ (H \ U)
    let δ := ∑ x ∈ S, (7 - spokes G H x)
    (∑ x ∈ J, bareDegree G x) ≤ 5 * J.card + 3 * S.card + δ ∧
    (∑ x ∈ J, bareDegree G x) ≤ 5 * J.card + 3 * S.card + 2 * T.card ∧
    (5 * J.card + 3 * S.card + δ ≤ (∑ x ∈ J, bareDegree G x) →
      ∀ x ∈ S, bareDegree G x = 8 + (7 - spokes G H x)) ∧
    (5 * J.card + 3 * S.card + 2 * T.card ≤ (∑ x ∈ J, bareDegree G x) →
      ∀ x ∈ T, bareDegree G x = 10) := by
  dsimp only
  have hPart := card_sdiff_add_card_inter J H
  have hSplit := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hLS := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLS
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  have hA (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 + (7 - spokes G H x) := by
    have hxH := (mem_inter.mp hx).2
    by_cases h8 : spokes G H x = 8
    · simp [h8,hU x hxH h8]
    · exact hGrade x hxH h8
  have hB (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 + (if x ∉ U then 2 else 0) := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · simp [hxU,hU x hxH (mem_filter.mp hxU).2]
    · simpa [hxU] using hCap x hxH
  have hAS := sum_le_sum hA
  have hBS := sum_le_sum hB
  have hF : (S.filter fun x => x ∉ U) = J ∩ (H \ U) := by ext x; simp [S,and_assoc]
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hAS
  rw [sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,hF,sum_const,smul_eq_mul] at hBS
  change (∑ x ∈ J ∩ H, bareDegree G x) ≤ (J ∩ H).card * 8 + _ at hAS hBS
  change (∑ x ∈ S, bareDegree G x) ≤ S.card * 8 + _ at hAS hBS
  change _ + (∑ x ∈ S, bareDegree G x) = _ at hSplit
  change (J \ H).card + S.card = J.card at hPart
  change _ ≤ 5 * J.card + 3 * S.card + (∑ x ∈ S, (7 - spokes G H x)) ∧
    _ ≤ 5 * J.card + 3 * S.card + 2 * (J ∩ (H \ U)).card ∧ _ ∧ _
  refine ⟨by omega,by omega,?_,?_⟩
  · intro hEq
    change 5 * J.card + 3 * S.card + (∑ x ∈ S, (7 - spokes G H x)) ≤ _ at hEq
    have hSum : (∑ x ∈ S, bareDegree G x) = ∑ x ∈ S, (8 + (7 - spokes G H x)) := by
      rw [sum_add_distrib,sum_const,smul_eq_mul]
      omega
    exact (sum_eq_sum_iff_of_le hA).mp hSum
  · intro hEq x hx
    change 5 * J.card + 3 * S.card + 2 * (J ∩ (H \ U)).card ≤ _ at hEq
    have hSum : (∑ x ∈ S, bareDegree G x) = ∑ x ∈ S, (8 + (if x ∉ U then 2 else 0)) := by
      rw [sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,hF,sum_const,smul_eq_mul]
      omega
    obtain ⟨hxJ,hxX⟩ := mem_inter.mp hx
    have hxS : x ∈ S := mem_inter.mpr ⟨hxJ,(mem_sdiff.mp hxX).1⟩
    have hxU : x ∉ U := (mem_sdiff.mp hxX).2
    simpa [hxU] using (sum_eq_sum_iff_of_le hB).mp hSum x hxS

#print axioms noP_five_isolated_low_grade
#print axioms noP_five_isolated_low_raw
end Erdos151.Order67.ThirteenHighThirteen
