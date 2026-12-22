import Order67ThirteenHighTwelveNoPTenMixedCentersNoBareRound4
import Order67ThirteenHighTwelveNoPTenMixedAllPureRound4
/-! The three exterior centers are independent and each has exactly two leaves. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes bare_grade_spoke_split)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_center_two_leaves_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    G.IsIndepSet X ∧ ∀ p ∈ X, bareContacts G U p = 2 := by
  intro U X
  have hCenters := rank_twelve_no_p_ten_mixed_centers_grade_nine_round4 ctx hH hAlpha hP h10
  have hNoBare := rank_twelve_no_p_ten_mixed_centers_no_bare_round4 ctx hH hAlpha hP h10
  have hPure := rank_twelve_no_p_ten_mixed_all_highs_nine_pure_round4 ctx hH hAlpha hP h10
  have hXind : G.IsIndepSet X := by
    intro p hp q hq hpq hAdj
    exact hNoBare p hp q hq ((hPure p (mem_sdiff.mp hp).1).2 q hAdj)
  refine ⟨ hXind,?_⟩
  intro p hpX
  have hpType := hCenters p hpX
  have hSplit := bare_grade_spoke_split (G := G) (H := H) p
  have hHigh : bareContacts G H p = 2 := by omega
  have heq : H.filter (Bare G p) = U.filter (Bare G p) := by
    ext q
    constructor
    · intro hq
      have hqH := (mem_filter.mp hq).1
      have hpq := (mem_filter.mp hq).2
      have hqU : q ∈ U := by
        by_contra hn
        exact hNoBare p hpX q (mem_sdiff.mpr ⟨ hqH,hn⟩) hpq
      exact mem_filter.mpr ⟨ hqU,hpq⟩
    · intro hq
      exact mem_filter.mpr ⟨ (mem_filter.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  change (U.filter (Bare G p)).card = 2
  rw [← heq]
  exact hHigh
#print axioms rank_twelve_no_p_ten_mixed_center_two_leaves_round4
end Erdos151.Order67
