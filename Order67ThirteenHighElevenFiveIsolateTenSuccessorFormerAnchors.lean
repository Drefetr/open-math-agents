import Order67ThirteenHighElevenFiveIsolateTenSuccessorEquality

/-! The six former high spokes are forced to the exact (8,7) profile. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open Classical

/-- Every high vertex in the bare row of an isolate-terminal (10,4) anchor
is retained by the equality successor and has exact profile (8,7). -/
theorem rank_eleven_five_eights_ten_anchor_former_highs_exact_eight_seven
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p = 4)
    (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hChain : EnlargementChain (ManyHigh.bareRow G p) J 1) :
    ∀ q ∈ ManyHigh.bareRow G p ∩ H,
      q ∈ J ∧ spokes G H q = 7 ∧ bareDegree G q = 8 := by
  have hRet := rank_eleven_five_eights_ten_anchor_successor_keeps_all_high_spokes
    c hH hAlpha hMany hpH hp10 hp4 hJ hJ11 hChain
  have hSeven := rank_eleven_five_eights_ten_anchor_successor_ordinary_highs_seven_spoked
    c hH hAlpha hMany hpH hp10 hp4 hJ hJ11 hChain
  intro q hq
  have hqH : q ∈ H := (mem_inter.mp hq).2
  have hqBare : Bare G p q := (mem_filter.mp (mem_inter.mp hq).1).2
  have hqBareSymm : Bare G q p := by
    rcases hqBare with ⟨hAdj, hNoTriangle⟩
    refine ⟨hAdj.symm, ?_⟩
    intro hTriangle
    obtain ⟨w, hwq, hwp⟩ := hTriangle
    exact hNoTriangle ⟨w, hwp, hwq⟩
  have hqJ : q ∈ J := hRet hq
  have hqSpoke := hSeven q (mem_inter.mpr ⟨hqJ, hqH⟩)
  have hqNotU : q ∉ H.filter fun y => spokes G H y = 8 := by
    intro hqU
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      hqH (mem_filter.mp hqU).2 hpH hqBareSymm.1).elim
  have hq7 : spokes G H q = 7 := by
    rcases hqSpoke with hq8 | hq7
    · exact (hqNotU (mem_filter.mpr ⟨hqH, hq8⟩)).elim
    · exact hq7
  have hq8 : bareDegree G q ≤ 8 :=
    rank_eleven_five_eights_seven_spoke_bare_degree_le_eight c hH hAlpha hMany hqH hq7
  have hRowPos : 0 < (ManyHigh.bareRow G q ∩ H).card := by
    apply card_pos.mpr
    refine ⟨p, mem_inter.mpr ?_⟩
    constructor
    · exact mem_filter.mpr ⟨mem_univ p, hqBareSymm⟩
    · exact hpH
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) q).1
  have hDegreeLower : 8 ≤ bareDegree G q := by omega
  have hDegreeExact : bareDegree G q = 8 := by omega
  exact ⟨hqJ, hq7, hDegreeExact⟩

#print axioms rank_eleven_five_eights_ten_anchor_former_highs_exact_eight_seven

end Erdos151.Order67
