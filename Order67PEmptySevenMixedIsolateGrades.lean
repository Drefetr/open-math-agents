import Order67PEmptySevenMixedIsolateFreeFinish

/-! Exact grades in a five-hub terminal that omits the exceptional isolate. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_five_omitted_isolate_grades
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hRaw : 88 ≤ ∑ x ∈ J, bareDegree G x)
    (hDef : (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0) :
    ∀ x ∈ J ∩ H, bareDegree G x = 9 ∧
      (spokes G H x ≠ 8 → spokes G H x = 7) := by
  apply noP_eight_mixed_five_selected_high_grades hLow hSpokes _ hn ht hRaw hDef
  intro x hx hx7
  by_cases hx8 : spokes G H x = 8
  · exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hx hx8
  · have h11 := (noP_grade_caps_of_eight_spoke_count_ge_seven
      hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge).1 x hx
    have hn11 := noP_seven_or_eight_bare_grade_ne_eleven hG hNo14 hH hLow
      hSpokes hAlpha hP hCount.ge (by omega) hx
    have hx7' : spokes G H x = 7 := by have := hSpokes x hx; omega
    have hn10 : bareDegree G x ≠ 10 := fun h =>
      noP_seven_mixed_grade_ten_seven_impossible hG hNo14 hH hLow hSpokes hAlpha hP
        hCount hu hu8 hv hv8 huv.1 hx hx7' h
    omega

#print axioms noP_seven_mixed_five_omitted_isolate_grades

end Erdos151.Order67.ThirteenHighThirteen
