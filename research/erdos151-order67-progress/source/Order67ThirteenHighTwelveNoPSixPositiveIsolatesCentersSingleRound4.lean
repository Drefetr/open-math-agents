import Order67ThirteenHighTwelveNoPSixPositiveIsolatesMixedTerminalFiveRound4
import Order67ThirteenHighTwelveNoPSixMixedFiveNoMarkPairsRound4

/-! With two exceptional marks every nonmarked high has at most one marked bare neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_positive_isolates_centers_single_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hPositive : 0 < (H.filter (fun z => spokes G H z = 8 ∧ bareContacts G H z = 0)).card) :
    ∀ p ∈ H, spokes G H p ≠ 8 →
      bareContacts G (H.filter (fun y => spokes G H y = 8)) p ≤ 1 := by
  let U := H.filter fun y => spokes G H y = 8
  intro p hpH hpNot8
  by_contra! hn
  change 1 < bareContacts G U p at hn
  have hpPos : 0 < bareContacts G U p := by omega
  obtain ⟨u,hu⟩ := card_pos.mp hpPos
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have hup := flipBare hpu
  obtain ⟨J,hJ,hLoc,hJ12,hChain,hpJ,hWidth,hR,hK,hD⟩ :=
    rank_twelve_no_p_six_bare_mixed_terminal_round4 ctx hH hAlpha hP h6 huH hu8 hpH hup
  have h5 := rank_twelve_no_p_six_positive_isolates_mixed_terminal_five_round4 ctx hH hAlpha hP h6 hPositive
    huH hu8 hpH hup hJ hLoc hJ12 hpJ hWidth hR hK hD
  have hTopo := rank_twelve_no_p_six_mixed_five_no_mark_pairs_round4 ctx hH hAlpha hP h6 huH hu8 hpH hpNot8 hup hJ hpJ (by omega) h5
  have hSub : U.filter (Bare G p) ⊆ {u} := by
    intro z hz
    obtain ⟨hzU,hpz⟩ := mem_filter.mp hz
    have he := hTopo.1 z hzU hpz
    exact mem_singleton.mpr he
  have hh := card_le_card hSub
  change bareContacts G U p ≤ 1 at hh
  omega

#print axioms rank_twelve_no_p_six_positive_isolates_centers_single_round4
end Erdos151.Order67
