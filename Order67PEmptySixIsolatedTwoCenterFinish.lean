import Order67PEmptySixIsolatedTwoCenterNear
import Order67PEmptyIsolatedNearHolderCapacity
import Order67PEmptySixNoMixedFive

/-! The private-holder count excludes six ordinary-isolated eight-spoke hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem noP_six_isolated_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y) : False := by
  obtain ⟨v,hv,hv10,hv5,_⟩ :=
    noP_six_isolated_forces_grade_ten_five_spokes hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (H.filter (fun y => spokes G H y = 8)).card by omega)
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  apply noP_near_holder_capacity_impossible hG hNo14 huH hu8
  intro I hI hn ht hr
  obtain ⟨hSat,hPure⟩ := noP_six_isolated_two_center_near_initial hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hIso hv hv10 hv5 huH hu8 hI hn ht hr
  exact ⟨hSat,fun x hx y _ hxy => hPure x hx y hxy⟩
#print axioms noP_six_isolated_impossible
open Classical in
theorem noP_six_forces_ordinary_mixed_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6) :
    ∃ u ∈ H, spokes G H u = 8 ∧ ∃ v ∈ H, spokes G H v ≠ 8 ∧ G.Adj u v := by
  by_contra! hNoMixed
  apply noP_six_isolated_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount
  intro u hu hu8 v hv
  exact noP_six_no_mixed_hubs_high_isolated hG hNo14 hH hLow hSpokes hAlpha hP hCount
    hNoMixed hu hu8 hv

#print axioms noP_six_forces_ordinary_mixed_edge
end Erdos151.Order67.ThirteenHighThirteen
