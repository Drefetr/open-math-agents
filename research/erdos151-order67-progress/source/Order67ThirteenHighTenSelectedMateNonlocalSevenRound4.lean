import Order67ThirteenHighTenMAtMostTwoSelectedMatePurity
/-! Selected (9,5) low-mate bridge under the actual seven-spoke cap. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_nonlocal_y_low_mate_bridge_seven_cap_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    {y w : Fin 67} (hyH : y ∈ H) (hy9 : bareDegree G y = 9) (hy5 : spokes G H y = 5)
    (hwH : w ∈ H) (hyw : Bare G y w) (hwSmall : bareDegree G w ≤ 8)
    (hNonlocal : ¬ OrdinaryLocal G (bareRow G y)) :
    (∀ x, G.Adj y x → Bare G y x) ∧
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧
        y ∉ J ∧ 3 ≤ bareContacts G (J ∩ H) y ∧
        ((J ∩ H).card = 5 ∧ 4 ≤ ((J ∩ H).filter (fun x => bareDegree G x = 9)).card ∨
          (J ∩ H).card = 6) := by
  refine ⟨?_,?_⟩
  · exact thirteen_ten_nine_five_low_mate_pure_of_seven_spoke_cap
      hG hNo14 hAlpha hLow hGrade hH hSp hyH hy9 hy5 hwH hyw hwSmall
  · exact thirteen_ten_nonlocal_y_profile_cases hG hNo14 hAlpha hLow hGrade hy9 hy5 hNonlocal
#print axioms thirteen_ten_nonlocal_y_low_mate_bridge_seven_cap_round4
end
end Erdos151.Order67.ElevenHighThirteen
