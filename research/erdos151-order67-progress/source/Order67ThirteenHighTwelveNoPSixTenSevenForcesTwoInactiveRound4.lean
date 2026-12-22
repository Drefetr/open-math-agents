import Order67ThirteenHighTwelveNoPSixTenSevenForcesSinglePairRound4
import Order67ThirteenHighTwelveNoPSixTenSevenOneLeafInactiveNeighborRound4

/-! A ten-seven high forces two distinct inactive ten-six highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_forces_two_inactive_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hvH : v ∈ H) (hv10 : bareDegree G v = 10) (hv7 : spokes G H v = 7) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ d ∈ H, ∃ e ∈ H, d ≠ e ∧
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
  exact ⟨d,hdH,e,heH,hde,hd10,hd6,hdZero,he10,he6,heZero⟩

#print axioms rank_twelve_no_p_six_ten_seven_forces_two_inactive_round4
end Erdos151.Order67
