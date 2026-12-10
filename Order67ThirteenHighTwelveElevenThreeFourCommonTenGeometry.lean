import Order67ThirteenHighTwelveElevenThreeFourCommonSix

/-! A common grade-ten spoke sees every high outside both hub rows. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_eleven_three_four_common_ten_geometry
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4)
    (hx : x ∈ (bareRow G u ∩ H) ∩ (bareRow G v ∩ H)) (hx10 : bareDegree G x = 10) :
    ((bareRow G u ∩ H) ∩ (bareRow G v ∩ H)).card = 7 ∧
    H.filter (Bare G x) = H \ ((bareRow G u ∩ H) ∪ (bareRow G v ∩ H)) := by
  let U := bareRow G u ∩ H
  let V := bareRow G v ∩ H
  let C := U ∩ V
  let N := H.filter (Bare G x)
  let O := H \ (U ∪ V)
  have hxU := (mem_inter.mp hx).1
  have hxV := (mem_inter.mp hx).2
  have hxH := (mem_inter.mp hxU).2
  have hux := (mem_filter.mp (mem_inter.mp hxU).1).2
  have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hx10
  have hsNe6 : spokes G H x ≠ 6 := fun he =>
    rank_twelve_eleven_three_no_ten_six_neighbor c hH hAlpha hSpokes huH hu11 hu3 hxH hux hx10 he
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hCut2 := (bare_row_cut (G := G) (H := H) x).2
  have hN5 : 5 ≤ N.card := by
    have he : bareContacts G H x = N.card := rfl
    omega
  have hSub : N ⊆ O := by
    intro y hy
    have hyH := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2
    have hyU : y ∉ U := by
      intro hyU
      exact bare_row_independent u (mem_inter.mp hxU).1 (mem_inter.mp hyU).1 hxy.1.ne hxy.1
    have hyV : y ∉ V := by
      intro hyV
      exact bare_row_independent v (mem_inter.mp hxV).1 (mem_inter.mp hyV).1 hxy.1.ne hxy.1
    exact mem_sdiff.mpr ⟨ hyH, by simp [hyU, hyV] ⟩
  have hU8 : U.card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change U.card + spokes G H u = bareDegree G u at hc
    omega
  have hV7 : V.card = 7 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change V.card + spokes G H v = bareDegree G v at hc
    omega
  have hUVsub : U ∪ V ⊆ H := union_subset inter_subset_right inter_subset_right
  have hUunion : U ⊆ U ∪ V := subset_union_left
  have hUnion8 := card_le_card hUunion
  have hCards := card_sdiff_add_card_inter H (U ∪ V)
  have he : H ∩ (U ∪ V) = U ∪ V := inter_eq_right.mpr hUVsub
  rw [he, hH] at hCards
  change O.card + (U ∪ V).card = 13 at hCards
  have hO5 : O.card ≤ 5 := by omega
  have hNC := card_le_card hSub
  have hEq : N = O := eq_of_subset_of_card_le hSub (by omega)
  have hUnion := card_union_add_card_inter U V
  change (U ∪ V).card + C.card = U.card + V.card at hUnion
  have hC7 : C.card = 7 := by omega
  exact ⟨ hC7, hEq ⟩

#print axioms rank_twelve_eleven_three_four_common_ten_geometry
end Erdos151.Order67
