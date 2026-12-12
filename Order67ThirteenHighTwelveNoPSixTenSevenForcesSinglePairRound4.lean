import Order67ThirteenHighTwelveNoPSixTenSevenOneLeafUniquePairRound4
import Order67ThirteenHighTwelveNoPSixTenSevenTerminalSelectedARound4

/-! Existence of a ten-seven high forces a pair of one-leaf ten-seven highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_forces_single_pair_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hvH : v ∈ H) (hv10 : bareDegree G v = 10) (hv7 : spokes G H v = 7) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ p ∈ H, ∃ q ∈ H, Bare G p q ∧
      bareDegree G p = 10 ∧ spokes G H p = 7 ∧ (bareRow G p ∩ U).card = 1 ∧
      bareDegree G q = 10 ∧ spokes G H q = 7 ∧ (bareRow G q ∩ U).card = 1 ∧
      (∀ y ∈ H, Bare G p y → bareDegree G y = 10 → spokes G H y = 7 → y = q) := by
  intro U
  obtain ⟨J,hJ,hLoc,hJ12,hChain,hvJ,hS7,hK5,hKeep,hGradesU,hGradesX,hD,hContact,hRaw,hEff⟩ :=
    rank_twelve_no_p_six_ten_seven_terminal_retains_round4 ctx hH hAlpha hP h6 hvH hv10 hv7
  obtain ⟨p,hpS,hp10,hp7⟩ := rank_twelve_no_p_six_ten_seven_terminal_selects_ten_seven_round4
    ctx hH hAlpha hP h6 hJ12 hS7 hK5 hRaw hD
  have hpJ := (mem_inter.mp hpS).1
  have hpH := (mem_inter.mp hpS).2
  have hpN := rank_twelve_no_p_six_ten_seven_high_neighbors_round4 ctx hH hAlpha hP h6 hpH hp10 hp7
  change 1 ≤ (bareRow G p ∩ U).card ∧ _ at hpN
  have hSub : bareRow G p ∩ U ⊆ U \ J := by
    intro z hz
    have hpz := (mem_filter.mp (mem_inter.mp hz).1).2
    exact mem_sdiff.mpr ⟨(mem_inter.mp hz).2,fun hzJ => hJ hpJ hzJ hpz.1.ne hpz.1⟩
  have hBound := card_le_card hSub
  have hCard := card_sdiff_add_card_inter U J
  rw [inter_comm] at hCard
  change (U \ J).card + (J ∩ U).card = U.card at hCard
  change (J ∩ U).card = 5 at hK5
  change U.card = 6 at h6
  have hpOne : (bareRow G p ∩ U).card = 1 := by omega
  obtain ⟨q,hqH,hpq,hq10,hq7,hqOne,hUnique⟩ :=
    rank_twelve_no_p_six_ten_seven_one_leaf_unique_pair_round4 ctx hH hAlpha hP h6 hpH hp10 hp7 hpOne
  exact ⟨p,hpH,q,hqH,hpq,hp10,hp7,hpOne,hq10,hq7,hqOne,hUnique⟩

#print axioms rank_twelve_no_p_six_ten_seven_forces_single_pair_round4
end Erdos151.Order67
