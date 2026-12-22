import Order67PEmptyFourMaximum
import Order67PEmptySevenMixedPair

/-! Bare grade nine gives each eight-spoke high a unique ordinary parent outside the hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_grade_nine_hub_parents
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    G.IsIndepSet U ∧ ∃ f : Fin 67 → Fin 67,
      ∀ x ∈ U, bareDegree G x = 9 →
        f x ∈ X ∧ Bare G x (f x) ∧ ∀ y ∈ H, G.Adj x y → y = f x := by
  intro U X
  obtain ⟨I,hI⟩ := G.exists_isNIndepSet_indepNum
  have h13 : I.card = 13 := hI.card_eq.trans hAlpha
  obtain ⟨hUI,_,_,_⟩ := noP_four_hubs_maximum_equality hG hNo14 hH hLow hSpokes hAlpha hP hCount
     hI.isIndepSet h13
  have hInd : G.IsIndepSet U := hI.isIndepSet.mono hUI
  have hExists (x : Fin 67) (hx : x ∈ U) (hb : bareDegree G x = 9) :
      ∃ y ∈ X, Bare G x y ∧ ∀ z ∈ H, G.Adj x z → z = y := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have hPos : 0 < bareContacts G H x := by
      obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
      change spokes G H x = 8 at hx8
      omega
    obtain ⟨y,hy⟩ := card_pos.mp hPos
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    have hyU : y ∉ U := fun he => hInd hx he hxy.1.ne hxy.1
    exact ⟨y,mem_sdiff.mpr ⟨hyH,hyU⟩,hxy,
      noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8 hyH hxy⟩
  let f (x : Fin 67) := if h : x ∈ U ∧ bareDegree G x = 9 then (hExists x h.1 h.2).choose else x
  refine ⟨hInd,f,?_⟩
  intro x hx hb
  simpa only [f,dif_pos (show x ∈ U ∧ bareDegree G x = 9 from ⟨hx,hb⟩)] using
    (hExists x hx hb).choose_spec

#print axioms noP_four_grade_nine_hub_parents
end Erdos151.Order67.ThirteenHighThirteen