import Order67ThirteenHighTen445477Exclusion
import Order67ThirteenHighTen481670
import Order67ThirteenHighTenGradeAtLeastNineLuna

/-! Original independence-ten alternatives after the grade threshold and three labelled shape exclusions. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open RankTenJoint (Shape445363 Shape477713 Shape481670)
open scoped Classical

def RealizesBareHighShape (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (B : SimpleGraph (Fin 13)) : Prop :=
  ∃ e : Fin 13 ↪ Fin 67, univ.map e = H ∧ ∀ i j, B.Adj i j ↔ Bare G (e i) (e j)

def RankTenRemainingShapes (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
  ((∃ v ∈ H, bareDegree G v = 9) ∧ ∀ v, bareDegree G v ≤ 9) ∨
    ((∃ v ∈ H, bareDegree G v = 10) ∧ (∀ v, bareDegree G v ≤ 10) ∧
      ¬ RealizesBareHighShape G H Shape445363 ∧
      ¬ RealizesBareHighShape G H Shape477713 ∧ ¬ RealizesBareHighShape G H Shape481670)

theorem rank_ten_original_remaining_shapes {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) : RankTenRemainingShapes G := by
  let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
  have hH : H.card = 13 := hc
  have hHigh (x : Fin 67) (hx : x ∈ H) : 5 ≤ bareDegree G x := (by decide : 5 ≤ 6).trans (mem_filter.mp hx).2
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hh
    exact hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hNo,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hNo hLow v⟩
  have hCap (x : Fin 67) : bareDegree G x ≤ 10 := by
    have hh := (TwelveHighUpper.bare_row_independent (G := G) x).card_le_indepNum
    rw [← hAlpha]
    exact hh
  by_cases hTen : ∃ x, bareDegree G x = 10
  · obtain ⟨x,hx⟩ := hTen
    have hxH : x ∈ H := mem_filter.mpr ⟨mem_univ _,by omega⟩
    refine Or.inr ⟨⟨x,hxH,hx⟩,hCap,?_,?_,?_⟩
    · rintro ⟨e,he,hadj⟩
      exact RankTenJoint.shape445_no_grade_ten_in_H ctx hH hAlpha hHigh he hadj x hxH hx
    · rintro ⟨e,he,hadj⟩
      exact RankTenJoint.shape477_no_grade_ten_in_H ctx hH hAlpha hHigh he hadj x hxH hx
    · rintro ⟨e,he,hadj⟩
      exact RankTenJoint.shape481670_no_grade_ten_in_H ctx hH hAlpha hHigh he hadj x hxH hx
  · have hNine (x : Fin 67) : bareDegree G x ≤ 9 := by
      have := hCap x
      have hh : bareDegree G x ≠ 10 := fun he => hTen ⟨x,he⟩
      omega
    obtain ⟨x,hx⟩ := RankTenLowDegreeLuna.thirteen_high_rank_ten_has_grade_at_least_nine hG hc hNo hAlpha
    exact Or.inl ⟨⟨x,mem_filter.mpr ⟨mem_univ _,by omega⟩,le_antisymm (hNine x) hx⟩,hNine⟩

#print axioms rank_ten_original_remaining_shapes
end Erdos151.Order67
