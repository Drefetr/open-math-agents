import Order67ElevenHighThirteenAfterNine
import Order67ThirteenHighTwelveNoPTenMixedAllCentersRound4
import Order67ThirteenHighTwelveNoPTenMixedEightEdgesBareRound4
/-! The high graph consists of exterior stars, eight-spoke pairs, and isolates. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes bare_grade_spoke_split)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_high_structure_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    X.card = 3 ∧
      (∀ p ∈ X, spokes G H p = 7 ∧ bareDegree G p ≤ 9 ∧
        bareContacts G U p ≤ 2 ∧ ∃ u ∈ U, Bare G u p) ∧
      (∀ u ∈ U, ∀ v ∈ H, G.Adj u v →
        Bare G u v ∧ ∀ z ∈ H, G.Adj u z → z = v) := by
  intro U X
  have hUH : U ⊆ H := filter_subset _ _
  have hX3 : X.card = 3 := by
    have hh := card_sdiff_add_card_inter H U
    rw [inter_eq_right.mpr hUH,hH] at hh
    change U.card = 10 at h10
    change X.card + U.card = 13 at hh
    omega
  have hCenters := rank_twelve_no_p_ten_mixed_all_centers_round4 ctx hH hAlpha hP h10
  obtain ⟨ p,hpX⟩ := card_pos.mp (by omega : 0 < X.card)
  obtain ⟨ hp7,hp9,x,hxU,hxp⟩ := hCenters p hpX
  have hpH := (mem_sdiff.mp hpX).1
  have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨ hpH,he⟩)
  have hxH := (mem_filter.mp hxU).1
  have hx8 := (mem_filter.mp hxU).2
  refine ⟨ hX3,?_,?_⟩
  · intro q hqX
    obtain ⟨ hq7,hq9,t,htU,htq⟩ := hCenters q hqX
    have hSplit := bare_grade_spoke_split (G := G) (H := H) q
    have hHC : bareContacts G H q ≤ 2 := by omega
    have hc := card_le_card (filter_subset_filter (Bare G q) hUH)
    change bareContacts G U q ≤ bareContacts G H q at hc
    exact ⟨ hq7,hq9,by omega,t,htU,htq⟩
  · intro u huU v hvH huv
    have huH := (mem_filter.mp huU).1
    have hu8 := (mem_filter.mp huU).2
    have huvBare : Bare G u v := by
      by_cases hv8 : spokes G H v = 8
      · exact rank_twelve_no_p_ten_mixed_eight_edges_bare_round4 ctx hH hAlpha hP h10
          hxH hx8 hpH hp8 hxp.1 huH hu8 hvH hv8 huv
      · exact rank_twelve_no_p_ten_mixed_bare ctx hH hAlpha hP h10 huH hu8 hvH hv8 huv
    refine ⟨ huvBare,?_⟩
    intro z hzH huz
    exact (rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP huH hu8 hvH hzH huvBare huz).symm
#print axioms rank_twelve_no_p_ten_mixed_high_structure_round4
end Erdos151.Order67
