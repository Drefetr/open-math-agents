import Order67PEmptyFiveMixedSelectedProfile

/-! Exact center-grade deficit forced by the five-hub mixed terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open Classical

/-- The three selected non-eight-spoke centers have total grade deficit at most
`3-e`, where `e` is the number of selected eight-spoke hubs with no mixed
bare contact. In particular the exceptional-hub count directly forces the
selected center profile close to degree ten. -/
theorem noP_five_mixed_terminal_selected_X_deficit
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    {u p : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hp : p ∈ H) (hpNot8 : spokes G H p ≠ 8) (hEdge : Bare G u p) :
    ∃ J : Finset (Fin 67),
      ∃ E Y : Finset (Fin 67),
        G.IsIndepSet J ∧ OrdinaryLocal G J ∧ p ∈ J ∧ u ∉ J ∧
        J.card = 12 ∧ (J ∩ H).card = 7 ∧
        bareContacts G (J \ H) u = 5 ∧
        (J ∩ (H.filter fun y => spokes G H y = 8)).card = 4 ∧
        E.card ≤ 3 ∧ Y.card = 3 ∧
        E = (J ∩ (H.filter fun y => spokes G H y = 8)).filter
          (fun y => bareContacts G H y = 0) ∧
        Y = (J ∩ H) \ (J ∩ (H.filter fun y => spokes G H y = 8)) ∧
        (∑ x ∈ Y, (10 - bareDegree G x)) ≤ 3 - E.card := by
  obtain ⟨J, hJ, hLocal, hpJ, huNotJ, hJ12, hWidth, hRet, hK4,
      hBudget, hLower, hEbound⟩ :=
    noP_five_mixed_terminal_selected_X_sum hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hp hpNot8 hEdge
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  let K := J ∩ U
  let E := K.filter fun y => bareContacts G H y = 0
  let Y := S \ K
  have hYcard : Y.card = 3 := by
    have hKsub : K ⊆ S := by
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
        (mem_filter.mp (mem_inter.mp hx).2).1⟩
    have hPart := card_sdiff_add_card_inter S K
    rw [inter_eq_right.mpr hKsub, hWidth, hK4] at hPart
    dsimp [Y]
    omega
  have hGrade (x : Fin 67) (hx : x ∈ Y) : bareDegree G x ≤ 10 := by
    have hxS := (mem_sdiff.mp hx).1
    exact noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (mem_inter.mp hxS).2
  have hDefEq :
      (∑ x ∈ Y, (10 - bareDegree G x)) + (∑ x ∈ Y, bareDegree G x) = 30 := by
    rw [← sum_add_distrib]
    calc
      (∑ x ∈ Y, ((10 - bareDegree G x) + bareDegree G x)) =
          ∑ x ∈ Y, (10 : ℕ) := by
        apply sum_congr rfl
        intro x hx
        have hd := hGrade x hx
        omega
      _ = 30 := by simp [hYcard]
  have hYsum : (∑ x ∈ Y, bareDegree G x) ≤ 30 := by
    have hh := sum_le_sum (s := Y) hGrade
    rw [sum_const, smul_eq_mul, hYcard] at hh
    exact hh
  have hLowDef : 27 + E.card ≤ ∑ x ∈ Y, bareDegree G x := by
    simpa [Y, E, K, S] using hLower
  have hDef : (∑ x ∈ Y, (10 - bareDegree G x)) ≤ 3 - E.card := by
    omega
  refine ⟨J, E, Y, hJ, hLocal, hpJ, huNotJ, hJ12, hWidth, hRet, hK4,
    hEbound, hYcard, ?_, ?_, hDef⟩
  · rfl
  · rfl

#print axioms noP_five_mixed_terminal_selected_X_deficit

end Erdos151.Order67.ThirteenHighThirteen
