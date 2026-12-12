import Order67ThirteenHighTwelveNoPSixTenSevenInactiveNeighborUniqueGeneralRound4
import Order67ThirteenHighTwelveNoPSixTenSevenForcesTwoInactiveRound4
import Order67ThirteenHighTwelveNoPSixTenSevenTerminalRetainsLowRound4
import Order67ThirteenHighTwelveNoPSixTenSevenTerminalInactiveCrossesRound4
import Order67ThirteenHighTwelveNoPSixTenSevenInactiveNeighborUniqueRound4

/-! A ten-seven high forces exactly two inactive ten-six highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_inactive_centers_bare_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hvH : v ∈ H) (hv10 : bareDegree G v = 10) (hv7 : spokes G H v = 7) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ d ∈ H, ∃ e ∈ H, Bare G d e ∧
      bareDegree G d = 10 ∧ spokes G H d = 6 ∧ bareContacts G U d = 0 ∧
      bareDegree G e = 10 ∧ spokes G H e = 6 ∧ bareContacts G U e = 0 := by
  intro U
  obtain ⟨p,hpH,q,hqH,hpq,hp10,hp7,hpLeaf,hq10,hq7,hqLeaf,hUnique⟩ :=
    rank_twelve_no_p_six_ten_seven_forces_single_pair_round4 ctx hH hAlpha hP h6 hvH hv10 hv7
  obtain ⟨d,hdH,hpd,hd10,hd6,hdZero⟩ :=
    rank_twelve_no_p_six_ten_seven_one_leaf_inactive_neighbor_round4 ctx hH hAlpha hP h6 hpH hp10 hp7 hpLeaf
  obtain ⟨e,heH,hqe,he10,he6,heZero⟩ :=
    rank_twelve_no_p_six_ten_seven_one_leaf_inactive_neighbor_round4 ctx hH hAlpha hP h6 hqH hq10 hq7 hqLeaf
  have hde : d ≠ e := by
    intro hh
    subst e
    exact hpq.2 ⟨d,hpd.1.symm,hqe.1.symm⟩
  obtain ⟨J,hJ,hLoc,hJ12,hChain,hpJ,hS7,hK5,hR,hKeep,hGradesU,hGradesX,hD,hContact,hRaw,hEff⟩ :=
    rank_twelve_no_p_six_ten_seven_terminal_retains_low_round4 ctx hH hAlpha hP h6 hpH hp10 hp7
  have hqRow : q ∈ bareRow G p := mem_filter.mpr ⟨mem_univ _,hpq⟩
  have hdRow : d ∈ bareRow G p := mem_filter.mpr ⟨mem_univ _,hpd⟩
  have hqJ : q ∈ J := hKeep (mem_inter.mpr ⟨hqRow,hqH⟩)
  have hdJ : d ∈ J := hKeep (mem_inter.mpr ⟨hdRow,hdH⟩)
  have hqd : q ≠ d := by intro hh; subst d; omega
  let E := (J ∩ H) \ (J ∩ U)
  have hTS : J ∩ U ⊆ J ∩ H := inter_subset_inter_left (filter_subset _ _)
  have hE2 : E.card = 2 := by
    change ((J ∩ H) \ (J ∩ U)).card = 2
    rw [card_sdiff_of_subset hTS,hS7,hK5]
  have hqE : q ∈ E := by
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hqJ,hqH⟩,?_⟩
    intro hh; have hq8 := (mem_filter.mp (mem_inter.mp hh).2).2; omega
  have hdE : d ∈ E := by
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hdJ,hdH⟩,?_⟩
    intro hh; have hd8 := (mem_filter.mp (mem_inter.mp hh).2).2; omega
  have hPair : E = {q,d} := by
    have hSub : ({q,d} : Finset (Fin 67)) ⊆ E := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hqE
      · exact hdE
    apply (eq_of_subset_of_card_le hSub ?_).symm
    simp [hE2,hqd]
  change (bareRow G q ∩ U).card = 1 at hqLeaf
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < (bareRow G q ∩ U).card)
  have hqu : Bare G q u := (mem_filter.mp (mem_inter.mp hu).1).2
  have huU := (mem_inter.mp hu).2
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have heJ : e ∉ J := fun hh => hJ hqJ hh hqe.1.ne hqe.1
  have hep : e ≠ p := by intro hh; subst e; omega
  have heO : e ∈ (H \ J).erase p := mem_erase.mpr ⟨hep,mem_sdiff.mpr ⟨heH,heJ⟩⟩
  have heNot : e ∉ U := by intro hh; have he8 := (mem_filter.mp hh).2; omega
  have hCross := rank_twelve_no_p_six_ten_seven_terminal_inactive_crosses_both_round4
    ctx hH hAlpha hP h6 hJ hLoc hJ12 hpH hp7 hpJ hK5 hR
    (mem_inter.mpr ⟨hdJ,hdH⟩) hd6 hqd hPair heO heNot heZero
  exact ⟨d,hdH,e,heH,flipBare hCross.2,hd10,hd6,hdZero,he10,he6,heZero⟩

#print axioms rank_twelve_no_p_six_ten_seven_inactive_centers_bare_round4
end Erdos151.Order67
