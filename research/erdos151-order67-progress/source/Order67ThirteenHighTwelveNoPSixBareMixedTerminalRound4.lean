import Order67ThirteenHighTwelveNoPSixConeTerminalRound4
import Order67ThirteenHighTwelveNoPSixConeDeficitRound4
import Order67ThirteenHighTwelveNoPSixConeElevenShapeRound4

/-! A bare mixed edge forces the full twelve-vertex cone terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_bare_mixed_terminal_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 12 ∧
      EnlargementChain (insert v ((lows H).filter (Bare G u))) J 3 ∧ v ∈ J ∧
      (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (J ∩ U).card ≤ 5 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 8 ≤ 2 * (J ∩ U).card := by
  intro U
  have hMiss : ∀ l ∈ (lows H).filter (Bare G u), ¬ G.Adj v l := by
    intro l hl hvl
    exact huv.2 ⟨l,(mem_filter.mp hl).2.1.symm,hvl.symm⟩
  obtain ⟨J,m,hJ,hLocal,hChain,hSize,hvJ,hCases⟩ :=
    rank_twelve_no_p_six_cone_terminal_round4 ctx hH hAlpha hP h6 huH hu8 hvH hMiss
  rcases hCases with h11 | h12
  · obtain ⟨hn,ht,hr⟩ := h11
    have hs := rank_twelve_no_p_six_cone_eleven_shape_round4 ctx hH hAlpha hP h6 huH hu8 hJ hLocal hn (by omega) hr
    have hh : 0 < bareContacts G (J ∩ H) u :=
      card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_inter.mpr ⟨hvJ,hvH⟩,huv⟩⟩
    have hp := bareContacts_partition (G := G) (I := J) (H := H) u
    exfalso
    omega
  · obtain ⟨hn,ht,hr⟩ := h12
    have hm : m = 3 := by omega
    subst m
    have hd := rank_twelve_no_p_six_cone_deficit_round4 ctx hH hAlpha hP h6 huH hu8 hJ hLocal (Or.inr ⟨by omega,hn⟩)
    exact ⟨J,hJ,hLocal,hn,hChain,hvJ,ht,hr,hd.1,hd.2.2 hn⟩

#print axioms rank_twelve_no_p_six_bare_mixed_terminal_round4
end Erdos151.Order67
