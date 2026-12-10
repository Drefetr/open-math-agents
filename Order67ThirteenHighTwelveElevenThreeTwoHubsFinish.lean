import Order67ThirteenHighTwelveElevenThreeTwoHubsNoCommonA

/-! Two (11,3) hubs are impossible by neighborhood overlap. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_no_two_eleven_three_hubs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv3 : spokes G H v = 3) : False := by
  let U := bareRow G u ∩ H
  let V := bareRow G v ∩ H
  let C := U ∩ V
  have hU8 : U.card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change U.card + spokes G H u = bareDegree G u at hc
    omega
  have hV8 : V.card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change V.card + spokes G H v = bareDegree G v at hc
    omega
  have hUVsub : U ∪ V ⊆ H := union_subset inter_subset_right inter_subset_right
  have hUnionCap : (U ∪ V).card ≤ 13 := by
    have hh := card_le_card hUVsub
    omega
  have hInterCard := card_union_add_card_inter U V
  change (U ∪ V).card + C.card = U.card + V.card at hInterCard
  have hCommon3 : 3 ≤ C.card := by omega
  have huv : ¬ Bare G u v := by
    intro huv
    obtain ⟨ x, hx ⟩ := card_pos.mp (by omega : 0 < C.card)
    have hxU := (mem_inter.mp hx).1
    have hxV := (mem_inter.mp hx).2
    have huvRow : v ∈ bareRow G u := mem_filter.mpr ⟨ mem_univ _, huv ⟩
    have hxRow := (mem_inter.mp hxU).1
    have hvx := (mem_filter.mp (mem_inter.mp hxV).1).2.1
    exact bare_row_independent u huvRow hxRow hvx.ne hvx
  have huU : u ∉ U := fun hx => (mem_filter.mp (mem_inter.mp hx).1).2.1.ne rfl
  have hvV : v ∉ V := fun hx => (mem_filter.mp (mem_inter.mp hx).1).2.1.ne rfl
  have hvU : v ∉ U := fun hx => huv (mem_filter.mp (mem_inter.mp hx).1).2
  have huV : u ∉ V := by
    intro hx
    have hvuBare := (mem_filter.mp (mem_inter.mp hx).1).2
    exact huv ⟨ hvuBare.1.symm, fun ⟨ a, hua, hva ⟩ => hvuBare.2 ⟨ a, hva, hua ⟩ ⟩
  have hUnionSub : U ∪ V ⊆ (H.erase u).erase v := by
    intro x hx
    have hxH := hUVsub hx
    have hxu : x ≠ u := by
      intro he
      subst x
      rcases mem_union.mp hx with hx | hx <;> contradiction
    have hxv : x ≠ v := by
      intro he
      subst x
      rcases mem_union.mp hx with hx | hx <;> contradiction
    exact mem_erase.mpr ⟨ hxv, mem_erase.mpr ⟨ hxu, hxH ⟩ ⟩
  have hH11 : ((H.erase u).erase v).card = 11 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨ hvu, hvH ⟩), card_erase_of_mem huH, hH]
  have hCap11 := card_le_card hUnionSub
  rw [hH11] at hCap11
  have hCommon5 : 5 ≤ C.card := by omega
  have hDef : (∑ x ∈ U, (7 - spokes G H x)) ≤ 4 :=
    (rank_twelve_eleven_three_local_row_budget c hH hAlpha hSpokes huH hu11 hu3).1
  have hEach : ∀ x ∈ C, 1 ≤ 7 - spokes G H x := by
    intro x hx
    have hxU := (mem_inter.mp hx).1
    have hxV := (mem_inter.mp hx).2
    have hxH := (mem_inter.mp hxU).2
    have hux := (mem_filter.mp (mem_inter.mp hxU).1).2
    have hvx := (mem_filter.mp (mem_inter.mp hxV).1).2
    have hs := hSpokes x hxH
    have hn : spokes G H x ≠ 7 := by
      intro he
      have hx9 := rank_twelve_seven_spokes_two_high_neighbors_degree_nine c hH hAlpha hSpokes
        huH hvH hvu hxH he hux hvx
      exact rank_twelve_eleven_three_no_common_seven_spoke c hH hAlpha hSpokes
        huH hu11 hu3 hvH hvu (by omega) hxH hux hvx hx9 he
    omega
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  have hSub : C ⊆ U := inter_subset_left
  have hBound := sum_le_sum_of_subset_of_nonneg (s := C) (t := U)
    (f := fun x => 7 - spokes G H x) hSub (by intros; omega)
  omega

#print axioms rank_twelve_no_two_eleven_three_hubs
end Erdos151.Order67
