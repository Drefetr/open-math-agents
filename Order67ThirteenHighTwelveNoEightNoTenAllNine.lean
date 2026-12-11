import Order67ThirteenHighTwelveNoEightNoTenAtMostOneLower
import Order67ThirteenHighTwelveNoEightNoTenOneLowerTwinCount
import Order67ThirteenHighTwelveNoEightNoTenOneLowerFourMarks
import Order67ThirteenHighTwelveNoEightOriginalSplit

/-! With no eight-spoke high, the branch containing a `(9,7)` high has thirteen grade-nine highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_a_all_grade_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) :
    ∀ u ∈ H, bareDegree G u = 9 := by
  intro u hu
  by_contra! hn
  have hu8 : bareDegree G u ≤ 8 := by have h := hB u hu; omega
  have hCap := rank_twelve_no_eight_no_ten_a_at_most_one_lower ctx hH hAlpha hSp hB haH ha9 ha7
  have hOnly (v : Fin 67) (hv : v ∈ H) (hne : v ≠ u) : bareDegree G v = 9 := by
    by_contra! h
    have hv8 : bareDegree G v ≤ 8 := by have hb := hB v hv; omega
    have hi : ({v, u} : Finset _) ⊆ H.filter (fun x => bareDegree G x ≤ 8) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨hv, hv8⟩
      · exact mem_filter.mpr ⟨hu, hu8⟩
    have hc := (card_le_card hi).trans hCap
    rw [card_pair hne] at hc
    omega
  have hUpper := rank_twelve_no_eight_no_ten_one_lower_at_most_four_marks ctx hH hAlpha hSp hB
    haH ha9 ha7 hu hu8 hOnly
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hLower := (rank_twelve_no_eight_no_ten_one_lower_maximum ctx hH hAlpha hSp hB
    haH ha9 ha7 hu hu8 hOnly hI.isIndepSet (hI.card_eq.trans hAlpha)).2.2.2
  exact rank_twelve_no_eight_no_ten_one_lower_four_marks_impossible ctx hH hAlpha hSp hB
    haH ha9 ha7 hu hu8 hOnly (by omega)

open Classical in
theorem rank_twelve_no_eight_original_all_grade_nine_or_grade_ten
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (∀ t ∈ H, spokes G H t ≤ 7) →
    ((∀ v ∈ H, bareDegree G v = 9) ∧ (∃ a ∈ H, spokes G H a = 7)) ∨
      ((∃ p ∈ H, bareDegree G p = 10) ∧ (∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)) := by
  intro H hSp
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _, h⟩)
  have ctx : ManyHigh.Context G H :=
    ⟨hG, hNo14, by omega, hLow, fun v hv => (hSp v hv).trans (by decide)⟩
  have hSplit := rank_twelve_no_eight_original_grade_ten_iff_no_nine_seven hG hHigh hNo14 hAlpha hSp
  by_cases hTen : ∃ p ∈ H, bareDegree G p = 10
  · exact Or.inr ⟨hTen, hSplit.mp hTen⟩
  · have hB (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 9 := by
      have hb := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hv
      by_contra! h
      exact hTen ⟨v, hv, by omega⟩
    have hA : ∃ a ∈ H, bareDegree G a = 9 ∧ spokes G H a = 7 := by
      by_contra! h
      exact hTen (hSplit.mpr (fun v hv hv9 hv7 => h v hv hv9 hv7))
    obtain ⟨a, haH, ha9, ha7⟩ := hA
    exact Or.inl ⟨rank_twelve_no_eight_a_all_grade_nine ctx hH hAlpha hSp hB haH ha9 ha7, a, haH, ha7⟩

#print axioms rank_twelve_no_eight_a_all_grade_nine
#print axioms rank_twelve_no_eight_original_all_grade_nine_or_grade_ten
end Erdos151.Order67
