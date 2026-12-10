import Order67ThirteenHighTwelveElevenFourUniqueFinish

/-! Two (11,3) hubs are impossible by neighborhood overlap. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_eleven_four_hubs_nonbare
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4) :
    ¬ Bare G u v := by
  let U := bareRow G u ∩ H
  let V := bareRow G v ∩ H
  let C := U ∩ V
  have hU7 : U.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change U.card + spokes G H u = bareDegree G u at hc
    omega
  have hV7 : V.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change V.card + spokes G H v = bareDegree G v at hc
    omega
  have hUVsub : U ∪ V ⊆ H := union_subset inter_subset_right inter_subset_right
  have hUnionCap : (U ∪ V).card ≤ 13 := by
    have hh := card_le_card hUVsub
    omega
  have hInterCard := card_union_add_card_inter U V
  change (U ∪ V).card + C.card = U.card + V.card at hInterCard
  have hCommon1 : 1 ≤ C.card := by omega
  have huv : ¬ Bare G u v := by
    intro huv
    obtain ⟨ x, hx ⟩ := card_pos.mp (by omega : 0 < C.card)
    have hxU := (mem_inter.mp hx).1
    have hxV := (mem_inter.mp hx).2
    have huvRow : v ∈ bareRow G u := mem_filter.mpr ⟨ mem_univ _, huv ⟩
    have hxRow := (mem_inter.mp hxU).1
    have hvx := (mem_filter.mp (mem_inter.mp hxV).1).2.1
    exact bare_row_independent u huvRow hxRow hvx.ne hvx
  exact huv

#print axioms rank_twelve_eleven_four_hubs_nonbare
end Erdos151.Order67
