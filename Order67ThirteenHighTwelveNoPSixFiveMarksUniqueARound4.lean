import Order67ThirteenHighTwelveNoPSixTenSevenHighNeighborsRound4

/-! A set selecting five marks cannot select two distinct ten-seven highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_five_marks_unique_ten_seven_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {x y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun z => spokes G H z = 8).card = 6)
    (hJ : G.IsIndepSet J) (hK : (J ∩ H.filter (fun z => spokes G H z = 8)).card = 5)
    (hxJ : x ∈ J) (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx7 : spokes G H x = 7)
    (hyJ : y ∈ J) (hyH : y ∈ H) (hy10 : bareDegree G y = 10) (hy7 : spokes G H y = 7) : x = y := by
  let U := H.filter fun z => spokes G H z = 8
  have hFind (a : Fin 67) (haJ : a ∈ J) (haH : a ∈ H) (ha10 : bareDegree G a = 10) (ha7 : spokes G H a = 7) :
      ∃ u ∈ U \ J, Bare G a u := by
    have hh := rank_twelve_no_p_six_ten_seven_high_neighbors_round4 ctx hH hAlpha hP h6 haH ha10 ha7
    change 1 ≤ (bareRow G a ∩ U).card ∧ _ at hh
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (bareRow G a ∩ U).card)
    have hau := (mem_filter.mp (mem_inter.mp hu).1).2
    exact ⟨u,mem_sdiff.mpr ⟨(mem_inter.mp hu).2,fun huJ => hJ haJ huJ hau.1.ne hau.1⟩,hau⟩
  obtain ⟨u,hu,hxu⟩ := hFind x hxJ hxH hx10 hx7
  obtain ⟨w,hw,hyw⟩ := hFind y hyJ hyH hy10 hy7
  have hCard := card_sdiff_add_card_inter U J
  rw [inter_comm] at hCard
  change (U \ J).card + (J ∩ U).card = U.card at hCard
  change (J ∩ U).card = 5 at hK
  change U.card = 6 at h6
  have hOne : (U \ J).card ≤ 1 := by omega
  have he : u = w := card_le_one.mp hOne u hu w hw
  subst w
  have huU := (mem_sdiff.mp hu).1
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hContact := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP huH hu8
  have hxF : x ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hxH,flipBare hxu⟩
  have hyF : y ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hyH,flipBare hyw⟩
  exact card_le_one.mp hContact x hxF y hyF

#print axioms rank_twelve_no_p_six_five_marks_unique_ten_seven_round4
end Erdos151.Order67
