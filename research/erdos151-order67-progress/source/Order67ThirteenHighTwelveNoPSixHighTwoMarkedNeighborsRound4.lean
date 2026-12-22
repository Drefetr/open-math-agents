import Order67ThirteenHighTwelveNoPSixBareMixedTerminalRound4

/-! No high has three marked bare neighbors in the six-mark branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_high_at_most_two_marked_bare_neighbors_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hvH : v ∈ H) :
    ((H.filter fun y => spokes G H y = 8).filter (Bare G v)).card ≤ 2 := by
  let U := H.filter fun y => spokes G H y = 8
  let F := U.filter (Bare G v)
  change F.card ≤ 2
  by_contra! hn
  obtain ⟨u,huF⟩ := card_pos.mp (show 0 < F.card by omega)
  obtain ⟨huU,hvu⟩ := mem_filter.mp huF
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  obtain ⟨J,hJ,hLoc,hJ12,hChain,hvJ,hWidth,hR,hK,hD⟩ :=
    rank_twelve_no_p_six_bare_mixed_terminal_round4 ctx hH hAlpha hP h6 huH hu8 hvH (flipBare hvu)
  change (J ∩ U).card ≤ 5 at hK
  change (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 8 ≤ 2 * (J ∩ U).card at hD
  have hK4 : 4 ≤ (J ∩ U).card := by omega
  have hSub : F ⊆ U \ J := by
    intro x hx
    obtain ⟨hxU,hvx⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨hxU,fun hxJ => hJ hvJ hxJ hvx.1.ne hvx.1⟩
  have hh := card_le_card hSub
  have hCard := card_sdiff_add_card_inter U J
  rw [inter_comm] at hCard
  change (U \ J).card + (J ∩ U).card = U.card at hCard
  change U.card = 6 at h6
  omega

#print axioms rank_twelve_no_p_six_high_at_most_two_marked_bare_neighbors_round4
end Erdos151.Order67
