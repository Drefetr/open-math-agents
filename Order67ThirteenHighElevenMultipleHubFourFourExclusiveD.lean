import Order67ThirteenHighElevenMultipleHubFourFourCommonDUnique
import Order67ThirteenHighElevenMultipleHubFourFourRowTypes
/-! Exclusive high spokes at each four-spoke hub have profile (10,6). -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_four_four_exclusive_spoke_D
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q s z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
    (hpq : p ≠ q) (hC5 : ((H.filter (Bare G p)).filter (Bare G q)).card = 5)
    (hs : s ∈ (H.filter (Bare G p)).filter (Bare G q)) (hs10 : bareDegree G s = 10) (hs6 : spokes G H s = 6)
    (hzS : z ∈ H.filter (Bare G p)) (hzT : z ∉ H.filter (Bare G q)) :
    bareDegree G z = 10 ∧ spokes G H z = 6 := by
  let S := H.filter (Bare G p)
  let C := S.filter (Bare G q)
  let D := S.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)
  change C.card = 5 at hC5
  change s ∈ C at hs
  have hD3 : D.card = 3 := rank_eleven_four_hub_saturated_row_three_D c hH hAlpha hpH hp11 hp4 hqH hq11 hpq hC5
  have hS7 : S.card = 7 := by
    have hh := (bare_row_cut (G := G) (H := H) p).1
    have he : bareRow G p ∩ H = S := by ext x; simp [bareRow,S,and_comm]
    rw [he,hp11,hp4] at hh
    omega
  have hDsub : D ⊆ S := filter_subset _ _
  have hCsub : C ⊆ S := filter_subset _ _
  have hsD : s ∈ D := mem_filter.mpr ⟨(mem_filter.mp hs).1,hs10,hs6⟩
  have hInter : D ∩ C = {s} := by
    ext x
    simp only [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hxD,hxC⟩
      have hx10 := (mem_filter.mp hxD).2.1
      have hx6 := (mem_filter.mp hxD).2.2
      exact (rank_eleven_four_four_common_D_unique c hH hAlpha hM2 hpH hp11 hp4 hqH hq11 hq4 hpq hC5 hxC hx10 hx6 hs hs10 hs6)
    · intro he
      subst x
      exact ⟨hsD,hs⟩
  have hDrest2 : (D \ C).card = 2 := by
    have hh := card_sdiff_add_card_inter D C
    rw [hInter,hD3] at hh
    simp at hh
    omega
  have hSrest2 : (S \ C).card = 2 := by
    have hh := card_sdiff_add_card_inter S C
    rw [inter_eq_right.mpr hCsub,hS7,hC5] at hh
    omega
  have hSub : D \ C ⊆ S \ C := by
    intro x hx
    exact mem_sdiff.mpr ⟨hDsub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  have hEq : D \ C = S \ C := eq_of_subset_of_card_le hSub (by omega)
  have hzC : z ∉ C := fun hz => hzT (mem_filter.mpr ⟨(mem_filter.mp hzS).1,(mem_filter.mp hz).2⟩)
  have hzD : z ∈ D := by
    have hzR : z ∈ S \ C := mem_sdiff.mpr ⟨hzS,hzC⟩
    rw [← hEq] at hzR
    exact (mem_sdiff.mp hzR).1
  exact (mem_filter.mp hzD).2
#print axioms rank_eleven_four_four_exclusive_spoke_D
end Erdos151.Order67
