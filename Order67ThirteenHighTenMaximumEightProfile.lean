import Order67ThirteenHighTenGradeEightOrdinaryDegreeLuna
import Order67ThirteenHighTenLowSixPrivateTotalLuna
import Order67ThirteenHighTenLowDegreeRowsOriginal

/-! The first pointwise row and the five-spoke bound under the actual grade-eight ceiling. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

def RankTenMaximumCases (G : SimpleGraph (Fin 67)) : Prop :=
  let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
  (∃ x, 9 ≤ bareDegree G x) ∨
    ((∃ x ∈ H, bareDegree G x = 8) ∧ ∀ x ∈ H,
      bareDegree G x ≤ 8 ∧
      RankTenLowDegreeLuna.Initial (bareDegree G x) (spokes G H x) (ordinaryContacts G (lows H) x)
        (G.degree x) (RankTenJoint.purity G x) ∧
      (bareDegree G x = 8 → G.degree x ≤ 10 ∧ spokes G H x ≤ 5))

theorem rank_ten_original_maximum_cases {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4)
    (hCount : highCount G = 13) (hNo : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 10) :
    RankTenMaximumCases G := by
  let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
  by_cases hBig : ∃ x, 9 ≤ bareDegree G x
  · exact Or.inl hBig
  have hHigh (x : Fin 67) (hx : x ∈ H) : 6 ≤ bareDegree G x := (mem_filter.mp hx).2
  have hCap (x : Fin 67) (_ : x ∈ H) : bareDegree G x ≤ 8 := by
    by_contra! hh
    exact hBig ⟨x,hh⟩
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hh
    exact hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hH : H.card = 13 := hCount
  have ctx : ManyHigh.Context G H := ⟨hG,hNo,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hNo hLow y⟩
  have hInit := RankTenLowDegreeLuna.actual_initial_profile ctx hH hAlpha hHigh hCap
  have hD (z : Fin 67) (hz : z ∈ H) (hb : bareDegree G z = 8) : G.degree z ≤ 10 :=
    RankTenLowDegreeLuna.grade_eight_ordinary_degree_le_ten ctx hH hAlpha
      (fun v hv => (by decide : 5 ≤ 6).trans (hHigh v hv)) hInit hz hb
  obtain ⟨x,hx⟩ := RankTenJoint.thirteen_high_rank_ten_has_grade_at_least_eight hG hCount hNo hAlpha
  have hxH : x ∈ H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  refine Or.inr ⟨⟨x,hxH,le_antisymm (hCap x hxH) hx⟩,?_⟩
  intro y hy
  refine ⟨hCap y hy,hInit y hy,fun hb => ⟨hD y hy hb,?_⟩⟩
  have h6 : spokes G H y ≤ 6 := RankTenLowDegreeLuna.initial_grade_spoke_bounds ctx hH hAlpha hCap hy
  have hNo6 : spokes G H y ≠ 6 := fun he => RankTenLowDegreeLuna.no_high_grade_eight_six ctx hH hAlpha hHigh hCap
    hD hy hb he
  change spokes G H y ≤ 5
  exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h6 hNo6)

#print axioms rank_ten_original_maximum_cases
end Erdos151.Order67
