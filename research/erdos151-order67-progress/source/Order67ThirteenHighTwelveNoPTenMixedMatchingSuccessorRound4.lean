import Order67ThirteenHighTwelveNoPTenMixedAnyMateTerminalSixRound4
import Order67ThirteenHighTwelveNoPLargeCone
/-! A matched high has an actual saturated six-eight-high successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_matching_successor_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let L := X.biUnion (fun p => U.filter (Bare G p))
    let M := U \ L
    ∀ u ∈ M, ∃ v ∈ M, Bare G u v ∧
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ v ∈ J ∧
        (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧ (J ∩ U).card = 6 ∧
        (∀ t, t ∉ J → t ≠ u → bareContacts G J t ≤ 2) := by
  intro U X L M u huM
  have hMatch := rank_twelve_no_p_ten_mixed_four_matching_round4 ctx hH hAlpha hP h10
  obtain ⟨v,⟨hvM,huv⟩,hUnique⟩ := hMatch.2 u huM
  have huU := (mem_sdiff.mp huM).1
  have hvU := (mem_sdiff.mp hvM).1
  have huH := (mem_filter.mp huU).1
  have hu8 := (mem_filter.mp huU).2
  have hvH := (mem_filter.mp hvU).1
  have hMiss : ∀ l ∈ (lows H).filter (Bare G u), ¬ G.Adj v l := by
    intro l hl hvl
    have hul := (mem_filter.mp hl).2
    exact huv.2 ⟨l,hul.1.symm,hvl.symm⟩
  have hLarge : 8 ≤ (H.filter fun x => spokes G H x = 8).card := by omega
  obtain ⟨J,hJ,hJ12,hChain,hvJ,hJ7,hRet⟩ :=
    rank_twelve_no_p_large_cone_terminal ctx hH hAlpha hP hLarge huH hu8 hvH hMiss
  have hTerm := rank_twelve_no_p_ten_mixed_any_mate_terminal_round4 ctx hH hAlpha hP h10 huH hu8 hvH hvJ huv hJ hJ12 hJ7 hRet
  have hSix := rank_twelve_no_p_ten_mixed_any_mate_terminal_six_round4 ctx hH hAlpha hP h10 huH hu8 hvH hvJ huv hJ hJ12 hJ7 hRet
  exact ⟨v,hvM,huv,J,hJ,hJ12,hvJ,hJ7,hRet,hSix,hTerm.2.2.2.2.1⟩
#print axioms rank_twelve_no_p_ten_mixed_matching_successor_round4
end Erdos151.Order67
