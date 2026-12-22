import Order67ThirteenHighTwelveNoEightMarkedFourMaximumSaturation

/-! Seven-spoke omitted-class vertices have no internal bare edge. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_marked_four_seven_spoke_no_internal
    {G : SimpleGraph (Fin 67)} {H T U : Finset (Fin 67)} {x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hUH : U ⊆ H) (hDisj : Disjoint T U)
    (hCross : bareContacts G T x = 2)
    (hxU : x ∈ U) (hyU : y ∈ U) (hx7 : spokes G H x = 7) :
    ¬ Bare G x y := by
  intro hxy
  have hxH := hUH hxU
  have hyH := hUH hyU
  have hb := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hxH
  have hs := rank_twelve_no_eight_sharp_grade_deficit_bound c hH hAlpha hSpokes hxH
  have hb9 : bareDegree G x ≤ 9 := by omega
  let N := T.filter (Bare G x)
  have hN2 : N.card = 2 := hCross
  have hyNot : y ∉ N := by
    intro hyN
    have hyT := (mem_filter.mp hyN).1
    exact (Finset.disjoint_left.mp hDisj hyT) hyU
  have hSub : insert y N ⊆ bareRow G x ∩ H := by
    intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | hz
    . exact mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hxy ⟩, hyH ⟩
    . have hzN := mem_filter.mp hz
      exact mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hzN.2 ⟩, hTH hzN.1 ⟩
  have hCount := card_le_card hSub
  rw [card_insert_of_notMem hyNot, hN2] at hCount
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  omega

#print axioms rank_twelve_marked_four_seven_spoke_no_internal
end Erdos151.Order67
