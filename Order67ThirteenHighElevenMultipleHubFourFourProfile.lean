import Order67ThirteenHighElevenMultipleHubFourFourCommonSeven
import Order67ThirteenHighElevenMultipleHubFourFourOverlapFive
import Order67ThirteenHighElevenMultipleHubFourFourRowThreeD
/-! The (4,4) pair has overlap five and a common (10,6) spoke. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_two_hubs_four_four_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
    (hpq : p ≠ q) :
    let S := H.filter (Bare G p)
    let C := S.filter (Bare G q)
    C.card = 5 ∧ ∃ s ∈ C, bareDegree G s = 10 ∧ spokes G H s = 6 := by
  let S := H.filter (Bare G p)
  let C := S.filter (Bare G q)
  let D := S.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6)
  obtain ⟨a,ha,ha7⟩ := rank_eleven_two_hubs_four_four_have_common_seven c hH hAlpha hM2 hpH hp11 hp4 hqH hq11 hq4 hpq
  have hCge := rank_eleven_four_four_common_seven_overlap_five c hH hAlpha hpH hp11 hp4 hqH hq11 hq4 hpq ha ha7
  have hCle := (rank_eleven_four_spoke_hubs_overlap_budget c hH hAlpha hpH hp11 hp4 hqH hq11 hpq).1
  change 5 ≤ C.card at hCge
  change C.card ≤ 5 at hCle
  have hC5 : C.card = 5 := by omega
  have hD3 : D.card = 3 := rank_eleven_four_hub_saturated_row_three_D c hH hAlpha hpH hp11 hp4 hqH hq11 hpq hC5
  have hS7 : S.card = 7 := by
    have hh := (bare_row_cut (G := G) (H := H) p).1
    have he : bareRow G p ∩ H = S := by ext x; simp [bareRow,S,and_comm]
    rw [he,hp11,hp4] at hh
    omega
  have hDsub : D ⊆ S := filter_subset _ _
  have hRest4 : (S \ D).card = 4 := by
    have hh := card_sdiff_add_card_inter S D
    rw [inter_eq_right.mpr hDsub,hS7,hD3] at hh
    omega
  have hSome : ∃ x ∈ C, x ∈ D := by
    by_contra hn
    push_neg at hn
    have hSub : C ⊆ S \ D := by
      intro x hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,hn x hx⟩
    have hh := card_le_card hSub
    omega
  obtain ⟨s,hsC,hsD⟩ := hSome
  have hsType := (mem_filter.mp hsD).2
  exact ⟨hC5,s,hsC,hsType⟩
#print axioms rank_eleven_two_hubs_four_four_profile
end Erdos151.Order67
