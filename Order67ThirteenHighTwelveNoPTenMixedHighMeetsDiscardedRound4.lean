import Order67ThirteenHighTwelveNoPTenMixedAllPureRound4
/-! A high nonadjacent to a mixed parent meets the discarded low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_high_meets_discarded_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hup : Bare G u p)
    (hyH : y ∈ H) (hpy : p ≠ y) (hNoAdj : ¬ G.Adj p y)
    (hJ : G.IsIndepSet J)
    (hNoEx : ∀ z, z ∉ J → z ≠ u → bareContacts G J z ≤ 2)
    (hSat : y ∈ J ∨ (y ∉ J ∧ y ≠ u ∧ 2 ≤ bareContacts G (J ∩ H) y)) :
    ∃ l ∈ ((lows H).filter (Bare G u)) \ J, Bare G y l := by
  let C := (lows H).filter (Bare G u)
  let M := H.filter (fun z => ∀ l ∈ C, ¬ G.Adj z l)
  have hClique : G.IsClique M := rank_twelve_no_eight_ten_missing_eight_spokes_clique ctx hH hAlpha hP huH hu8
  have hpM : p ∈ M := by
    apply mem_filter.mpr
    refine ⟨ hpH,?_⟩
    intro l hl hpl
    have hul := (mem_filter.mp hl).2
    exact hup.2 ⟨ l,hul.1.symm,hpl.symm⟩
  have hSome : ∃ l ∈ C, G.Adj y l := by
    by_contra hn
    have hyM : y ∈ M := by
      apply mem_filter.mpr
      refine ⟨ hyH,?_⟩
      intro l hl hyl
      exact hn ⟨ l,hl,hyl⟩
    exact hNoAdj (hClique hpM hyM hpy)
  obtain ⟨ l,hlC,hyl⟩ := hSome
  have hPure := (rank_twelve_no_p_ten_mixed_all_highs_nine_pure_round4 ctx hH hAlpha hP h10 y hyH).2
  have hylBare := hPure l hyl
  have hlLow : l ∉ H := (mem_sdiff.mp (mem_filter.mp hlC).1).2
  have hlJ : l ∉ J := by
    intro hlJ
    rcases hSat with hyJ | ⟨ hyJ,hyu,hy2⟩
    · exact hJ hyJ hlJ hylBare.1.ne hylBare.1
    · have hCap := hNoEx y hyJ hyu
      have hp := bareContacts_partition (G := G) (I := J) (H := H) y
      have hLow0 : bareContacts G (J \ H) y = 0 := by omega
      have hlF : l ∈ (J \ H).filter (Bare G y) := mem_filter.mpr ⟨ mem_sdiff.mpr ⟨ hlJ,hlLow⟩,hylBare⟩
      have hh : 0 < bareContacts G (J \ H) y := card_pos.mpr ⟨ l,hlF⟩
      omega
  exact ⟨ l,mem_sdiff.mpr ⟨ hlC,hlJ⟩,hylBare⟩
#print axioms rank_twelve_no_p_ten_mixed_high_meets_discarded_round4
end Erdos151.Order67
