import Order67ThirteenHighTwelveMaximumProfile
import Order67ThirteenHighTwelveNoEightSharpGrades
import Order67ThirteenHighTwelveNoEightGradeElevenFinish

/-! The maximum-set budget for rank twelve without the (9,7) type. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_noA_maximum_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    let X := I ∩ H
    let Z := X.filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)
    (∑ v ∈ I, bareDegree G v) ≤ 64 + 2 * X.card + Z.card ∧
    20 ≤ 2 * X.card + Z.card ∧
    (9 ≤ X.card → ∀ v ∈ X, bareDegree G v ≤ 9) := by
  intro X Z
  have hDef : (∑ v ∈ X, (7 - spokes G H v)) ≤ 2 :=
    rank_twelve_maximum_selected_deficit_le_two ctx hH hAlpha hSp hI hI12
  have hGrade (v : Fin 67) (hv : v ∈ H) := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hv
  have hEach (v : Fin 67) (hv : v ∈ X) :
      bareDegree G v ≤ 7 + (if v ∈ Z then 1 else 0) + 2 * (7 - spokes G H v) := by
    have hvH := (mem_inter.mp hv).2
    have hCap := hGrade v hvH
    by_cases h7 : spokes G H v = 7
    · have h8 : bareDegree G v ≤ 8 := by
        by_contra! hn
        by_cases h10 : bareDegree G v = 10
        · have := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hvH h10
          omega
        · exact hNoA v hvH (by omega) h7
      by_cases he : bareDegree G v = 8
      · have hvZ : v ∈ Z := mem_filter.mpr ⟨hv, he, h7⟩
        simp [hvZ, he]
      · split <;> omega
    · have hle := hSp v hvH
      by_cases h6 : spokes G H v = 6
      · have h9 : bareDegree G v ≤ 9 := by
          by_contra! hn
          have := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hvH (by omega)
          omega
        split <;> omega
      · split <;> omega
  have hZSub : Z ⊆ X := filter_subset _ _
  have hZSum : (∑ v ∈ X, (if v ∈ Z then (1 : ℕ) else 0)) = Z.card := by
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hZSub, sum_const, smul_eq_mul, mul_one]
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, hZSum] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun v hv => ctx.lowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart := sum_sdiff (f := bareDegree G) (show X ⊆ I from inter_subset_left)
  change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ X, bareDegree G v) = _ at hPart
  rw [sdiff_inter_self_left] at hPart
  have hCard : (I \ H).card + X.card = I.card := card_sdiff_add_card_inter I H
  have hB : (∑ v ∈ I, bareDegree G v) ≤ 64 + 2 * X.card + Z.card := by omega
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
    (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  refine ⟨hB, by omega, ?_⟩
  intro hX9 v hv
  have hvH := (mem_inter.mp hv).2
  have hcap := hGrade v hvH
  by_contra! hn
  have hv10 : bareDegree G v = 10 := by omega
  have hc5 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hvH hv10
  obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) v
  have hSub : H.filter (Bare G v) ⊆ H \ X := by
    intro w hw
    obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨hwH, fun hwX => hI (mem_inter.mp hv).1 (mem_inter.mp hwX).1 hvw.1.ne hvw.1⟩
  have hDeg := card_le_card hSub
  change bareContacts G H v ≤ (H \ X).card at hDeg
  rw [card_sdiff_of_subset (show X ⊆ H from inter_subset_right), hH] at hDeg
  omega

#print axioms rank_twelve_no_eight_noA_maximum_budget
end Erdos151.Order67
