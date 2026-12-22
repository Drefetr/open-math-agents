import Order67ThirteenHighTwelveElevenThreeFourCommonA

/-! A common (9,7) forces six shared high neighbors. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_eleven_three_four_common_at_least_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4) :
    6 ≤ ((bareRow G u ∩ H) ∩ (bareRow G v ∩ H)).card := by
  let U := bareRow G u ∩ H
  let V := bareRow G v ∩ H
  let C := U ∩ V
  obtain ⟨ a, ha, ha9, ha7 ⟩ := rank_twelve_eleven_three_four_common_a c hH hAlpha hSpokes
    huH hu11 hu3 hvH hvu hv11 hv4
  have haU := (mem_inter.mp ha).1
  have haV := (mem_inter.mp ha).2
  have haH := (mem_inter.mp haU).2
  have hua := (mem_filter.mp (mem_inter.mp haU).1).2
  have hva := (mem_filter.mp (mem_inter.mp haV).1).2
  obtain ⟨ I, hI, hLocal, hI10, hWidth, huI, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_retained_local_ten c hH hAlpha hSpokes
      huH hu11 hu3 haH hua ha9 ha7
  have hav : Bare G a v := ⟨ hva.1.symm, fun ⟨ x, hax, hvx ⟩ => hva.2 ⟨ x, hvx, hax ⟩ ⟩
  have hvI : v ∈ I := hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hav ⟩, hvH ⟩)
  have hSub : I ∩ H ⊆ H \ (U ∪ V) := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxU : x ∉ U := by
      intro hxU
      have hux := (mem_filter.mp (mem_inter.mp hxU).1).2.1
      exact hI huI hxI hux.ne hux
    have hxV : x ∉ V := by
      intro hxV
      have hvx := (mem_filter.mp (mem_inter.mp hxV).1).2.1
      exact hI hvI hxI hvx.ne hvx
    exact mem_sdiff.mpr ⟨ hxH, by simp [hxU, hxV] ⟩
  have hSubCard := card_le_card hSub
  rw [hWidth] at hSubCard
  have hUnionSub : U ∪ V ⊆ H := union_subset inter_subset_right inter_subset_right
  have hCards := card_sdiff_add_card_inter H (U ∪ V)
  have hInter : H ∩ (U ∪ V) = U ∪ V := inter_eq_right.mpr hUnionSub
  rw [hInter, hH] at hCards
  have hU8 : U.card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change U.card + spokes G H u = bareDegree G u at hc
    omega
  have hV7 : V.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change V.card + spokes G H v = bareDegree G v at hc
    omega
  have hUnion := card_union_add_card_inter U V
  change (U ∪ V).card + C.card = U.card + V.card at hUnion
  change 6 ≤ C.card
  omega

#print axioms rank_twelve_eleven_three_four_common_at_least_six
end Erdos151.Order67
