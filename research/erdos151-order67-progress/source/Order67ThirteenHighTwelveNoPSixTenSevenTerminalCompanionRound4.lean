import Order67ThirteenHighTwelveNoPSixFiveMarksUniqueARound4
import Order67ThirteenHighTwelveNoPSixTenSevenTerminalSelectedARound4

/-! The other selected nonmark in a saturated terminal is an inactive ten-six high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_terminal_companion_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hS7 : (J ∩ H).card = 7)
    (hK5 : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 5)
    (hRaw : (∑ x ∈ J, bareDegree G x) = 90)
    (hD : (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ p ∈ J ∩ H, ∃ q ∈ J ∩ H, p ≠ q ∧
      bareDegree G p = 10 ∧ spokes G H p = 7 ∧
      bareDegree G q = 10 ∧ spokes G H q = 6 ∧ bareContacts G U q = 0 := by
  intro U
  let E := (J ∩ H) \ (J ∩ U)
  have hTS : J ∩ U ⊆ J ∩ H := inter_subset_inter_left (filter_subset _ _)
  have hE2 : E.card = 2 := by
    change ((J ∩ H) \ (J ∩ U)).card = 2
    rw [card_sdiff_of_subset hTS,hS7,hK5]
  obtain ⟨p,hpS,hp10,hp7⟩ := rank_twelve_no_p_six_ten_seven_terminal_selects_ten_seven_round4
    ctx hH hAlpha hP h6 hJ12 hS7 hK5 hRaw hD
  have hpE : p ∈ E := by
    refine mem_sdiff.mpr ⟨hpS,?_⟩
    intro hh
    have hp8 := (mem_filter.mp (mem_inter.mp hh).2).2
    omega
  have hE1 : (E.erase p).card = 1 := by rw [card_erase_of_mem hpE,hE2]
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < (E.erase p).card by omega)
  have hqp : q ≠ p := (mem_erase.mp hq).1
  have hqE : q ∈ E := (mem_erase.mp hq).2
  have hqS := (mem_sdiff.mp hqE).1
  have hqJ := (mem_inter.mp hqS).1
  have hqH := (mem_inter.mp hqS).2
  have hpJ := (mem_inter.mp hpS).1
  have hpH := (mem_inter.mp hpS).2
  have hGrades := rank_twelve_no_p_six_ten_seven_terminal_grades_round4 ctx hH hAlpha hP h6 hJ12 hS7 hK5 hRaw hD
  have hqGrade := hGrades.2 q hqE
  have hqNot8 : spokes G H q ≠ 8 := by
    intro hh
    exact (mem_sdiff.mp hqE).2 (mem_inter.mpr ⟨hqJ,mem_filter.mpr ⟨hqH,hh⟩⟩)
  have hqCap := ctx.spokesCap q hqH
  have hqNot7 : spokes G H q ≠ 7 := by
    intro hh
    exact hqp (rank_twelve_no_p_six_five_marks_unique_ten_seven_round4 ctx hH hAlpha hP h6 hJ hK5
      hqJ hqH hqGrade.1 hh hpJ hpH hp10 hp7)
  have hq6 : spokes G H q = 6 := by omega
  have hpNeighbors := rank_twelve_no_p_six_ten_seven_high_neighbors_round4 ctx hH hAlpha hP h6 hpH hp10 hp7
  change 1 ≤ (bareRow G p ∩ U).card ∧ _ at hpNeighbors
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (bareRow G p ∩ U).card)
  have hpu := (mem_filter.mp (mem_inter.mp hu).1).2
  have huU := (mem_inter.mp hu).2
  have huJ : u ∉ J := fun hh => hJ hpJ hh hpu.1.ne hpu.1
  have hCard := card_sdiff_add_card_inter U J
  rw [inter_comm] at hCard
  change (U \ J).card + (J ∩ U).card = U.card at hCard
  change (J ∩ U).card = 5 at hK5
  change U.card = 6 at h6
  have hOne : (U \ J).card ≤ 1 := by omega
  have hqZero : bareContacts G U q = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    obtain ⟨hwU,hqw⟩ := mem_filter.mp hw
    have hwJ : w ∉ J := fun hh => hJ hqJ hh hqw.1.ne hqw.1
    have he : u = w := card_le_one.mp hOne u (mem_sdiff.mpr ⟨huU,huJ⟩) w (mem_sdiff.mpr ⟨hwU,hwJ⟩)
    subst w
    obtain ⟨huH,hu8⟩ := mem_filter.mp huU
    have hContact := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP huH hu8
    have hpF : p ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hpH,flipBare hpu⟩
    have hqF : q ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hqH,flipBare hqw⟩
    exact hqp (card_le_one.mp hContact q hqF p hpF)
  exact ⟨p,hpS,q,hqS,hqp.symm,hp10,hp7,hqGrade.1,hq6,hqZero⟩

#print axioms rank_twelve_no_p_six_ten_seven_terminal_companion_round4
end Erdos151.Order67
