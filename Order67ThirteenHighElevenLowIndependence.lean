import Order67LowNineResidualBudget
import Order67ManyHighUpperGradesLowNine
import Order67ThirteenHighElevenInitialGrades

/-! Low independence at most eight at thirteen highs and independence eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveAnchorFloor (ordinaryNeighbors mem_ordinaryNeighbors)

open Classical in
/-- There is no independent ten-set contained in the low vertices. -/
theorem rank_eleven_no_low_independent_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hIL : I ⊆ lows H) : False := by
  have hZero : (I ∩ H).card = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun x hx =>
      (mem_sdiff.mp (hIL (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
  obtain ⟨J, m, hJ, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hI
  have hJSize := (enlargement_chain_bounds hChain).1
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hZero] at hWidth
  have hRaw := independent_bare_sum_high_low_cap c.lowGrade (I := J) (r := 11)
    (fun v _ => (bare_degree_le_independence_number G v).trans_eq hAlpha)
  have hPart := card_sdiff_add_card_inter J H
  have hEff := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hEff
  have hRank : J.card = 10 ∨ J.card = 11 := by omega
  rcases hRank with h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocal h
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal h
    omega

open Classical in
/-- Every independent subset of the low vertices has size at most eight. -/
theorem rank_eleven_low_independent_card_le_eight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hI : G.IsIndepSet I) (hIL : I ⊆ lows H) : I.card ≤ 8 := by
  classical
  by_contra! hLarge
  obtain ⟨J, hJI, hJ9⟩ := exists_subset_card_eq hLarge
  have hJ := hI.mono (coe_subset.mpr hJI)
  have hJL := hJI.trans hIL
  have hMiss := c.low_nine_misses_at_most_eight (by omega : G.indepNum ≤ 13) hJ hJ9 hJL
  have hMissAll : ((univ \ J).filter fun x => (ordinaryNeighbors (G := G) J x).card = 0) ⊆
      ManyHigh.missedHighs G H J := by
    intro x hx
    obtain ⟨hxOut, hxZero⟩ := mem_filter.mp hx
    have hxJ := (mem_sdiff.mp hxOut).2
    have hxNo (a : Fin 67) (ha : a ∈ J) : ¬ G.Adj x a := by
      intro hEdge
      have hMem : a ∈ ordinaryNeighbors (G := G) J x := mem_ordinaryNeighbors.mpr ⟨ha, hEdge⟩
      have := card_pos.mpr ⟨a, hMem⟩
      omega
    have hxH : x ∈ H := by
      by_contra hxL
      have hIns := indep_insert_of_misses hJ hxNo
      have h10 : (insert x J).card = 10 := by rw [card_insert_of_notMem hxJ, hJ9]
      exact rank_eleven_no_low_independent_ten c hAlpha hIns h10
        (insert_subset (mem_sdiff.mpr ⟨mem_univ _, hxL⟩) hJL)
    exact mem_filter.mpr ⟨hxH, hxNo⟩
  exact low_nine_residue_budget_impossible c.fourFree c.no14 hJ hJ9
    (fun x hx => c.lowGrade x (mem_sdiff.mp (hJL hx)).2) ((card_le_card hMissAll).trans hMiss)

#print axioms rank_eleven_no_low_independent_ten
#print axioms rank_eleven_low_independent_card_le_eight
end Erdos151.Order67
