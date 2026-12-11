import Order67ThirteenHighTwelveNoPTenMixedOtherLeavesRound4
import Order67ThirteenHighTwelveNoPTenMixedThreeStarCountRound4
/-! Every low sees at most three of the six mixed leaves, one in each star at equality. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_low_three_leaves_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := fun p => U.filter (Bare G p)
    let L := X.biUnion F
    ∀ l ∉ H, bareContacts G L l ≤ 3 ∧
      (bareContacts G L l = 3 → ∀ p ∈ X, bareContacts G (F p) l = 1) := by
  intro U X F L l hlH
  have hStruct := rank_twelve_no_p_ten_mixed_high_structure_round4 ctx hH hAlpha hP h10
  change X.card = 3 ∧ _ at hStruct
  have hSix := rank_twelve_no_p_ten_mixed_six_leaves_round4 ctx hH hAlpha hP h10
  change L.card = 6 ∧ (U \ L).card = 4 ∧ (∀ p ∈ X, (F p).card = 2) ∧ _ at hSix
  have hBound (p : Fin 67) (hpX : p ∈ X) : bareContacts G (L \ F p) l ≤ 2 := by
    have hF2 := hSix.2.2.1 p hpX
    obtain ⟨ u,huF⟩ := card_pos.mp (by omega : 0 < (F p).card)
    have huU := (mem_filter.mp huF).1
    have hpu := (mem_filter.mp huF).2
    have hpH := (mem_sdiff.mp hpX).1
    have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp hpX).2 (mem_filter.mpr ⟨ hpH,he⟩)
    obtain ⟨ J,hJ,hJ12,hJX,hJ6,hRet,hSel,hNoEx,hLow⟩ :=
      rank_twelve_no_p_ten_mixed_terminal_other_leaves_round4 ctx hH hAlpha hP h10
        (mem_filter.mp huU).1 (mem_filter.mp huU).2 hpH hp8 (flipBare hpu)
    exact hLow l hlH
  exact rank_twelve_no_p_ten_mixed_three_star_count_round4 hStruct.1 rfl hSix.2.2.2 hBound
#print axioms rank_twelve_no_p_ten_mixed_low_three_leaves_round4
end Erdos151.Order67
