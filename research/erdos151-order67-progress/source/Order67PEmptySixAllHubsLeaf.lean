import Order67PEmptySixMixedTwoExceptionsFinish
import Order67PEmptySixMixedOneExceptionFinish
import Order67PEmptySixIsolatedTwoCenterFinish

/-! All six hubs have exactly one bare high neighbor and are pure. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_all_hubs_grade_nine_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6) :
    ∀ u ∈ H, spokes G H u = 8 →
      bareDegree G u = 9 ∧ bareContacts G H u = 1 ∧ ∀ w, G.Adj u w → Bare G u w := by
  let U := H.filter fun y => spokes G H y = 8
  let E := U.filter fun y => bareDegree G y = 8
  obtain ⟨x,hx,hx8,y,hy,hy8,hxy⟩ :=
    noP_six_forces_ordinary_mixed_edge hG hNo14 hH hLow hSpokes hAlpha hP hCount
  obtain ⟨a,ha,ha8,b,hb,hb8,hab⟩ :=
    noP_six_ordinary_mixed_forces_bare_mixed hG hNo14 hH hLow hSpokes hAlpha hP hCount hx hx8 hy hy8 hxy
  obtain ⟨J,hJ,hLocal,hbJ,haJ,hn,ht,hr,hk,hBudget⟩ :=
    noP_six_bare_high_edge_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount ha ha8 hb hab
  have hbS : b ∈ J ∩ H := mem_inter.mpr ⟨hbJ,hb⟩
  have hGrade (u : Fin 67) (huU : u ∈ U) : bareDegree G u = 9 := by
    rcases hk with h4 | h5
    · exact noP_six_bare_mixed_four_all_hubs_grade_nine hG hNo14 hH hLow hSpokes hAlpha hP
        hCount ha8 hJ hLocal haJ hbS hab hn ht hr h4 hBudget u huU
    have hCount2 : E.card ≤ 2 := (noP_six_bare_mixed_five_exception_bound hG hNo14 hH hLow hSpokes
      hAlpha hP hCount ha ha8 hJ hLocal haJ hbS hab hn ht hr h5).1
    have hNe1 : E.card ≠ 1 := noP_six_bare_mixed_one_exception_impossible hG hNo14 hH hLow hSpokes
      hAlpha hP hCount ha ha8 hb hb8 hab
    have hNe2 : E.card ≠ 2 := noP_six_bare_mixed_two_exceptions_impossible hG hNo14 hH hLow hSpokes
      hAlpha hP hCount ha ha8 hb hb8 hab
    obtain ⟨huH,hu8⟩ := mem_filter.mp huU
    have hu9 := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP huH hu8
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) u
    by_contra h
    have hu8' : bareDegree G u = 8 := by omega
    have huE : u ∈ E := mem_filter.mpr ⟨huU,hu8'⟩
    have hp := card_pos.mpr ⟨u,huE⟩
    omega
  intro u hu hu8
  have hu9 := hGrade u (mem_filter.mpr ⟨hu,hu8⟩)
  obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) u
  have hOne : bareContacts G H u = 1 := by omega
  refine ⟨hu9,hOne,?_⟩
  intro w huw
  by_cases hwH : w ∈ H
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < bareContacts G H u by omega)
    obtain ⟨hvH,huv⟩ := mem_filter.mp hv
    have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      hu hu8 hvH huv w hwH huw
    exact he.symm ▸ huv
  · exact noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP u hu hu8 w hwH huw

#print axioms noP_six_all_hubs_grade_nine_pure
end Erdos151.Order67.ThirteenHighThirteen