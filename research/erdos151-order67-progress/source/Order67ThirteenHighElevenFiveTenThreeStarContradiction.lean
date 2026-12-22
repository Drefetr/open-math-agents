import Order67ThirteenHighElevenFiveTenThreeStarSharedSpoke

/-! A five-isolate configuration cannot coexist with a three-spoke grade-ten center. -/

namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical

private theorem independent_union_of_no_edges_rank11 {G : SimpleGraph (Fin 67)}
    {A B : Finset (Fin 67)}
    (hA : G.IsIndepSet A) (hB : G.IsIndepSet B)
    (hMiss : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    G.IsIndepSet (A ∪ B : Finset (Fin 67)) := by
  intro x hx y hy hNe hAdj
  rcases mem_union.mp hx with hxA | hxB <;> rcases mem_union.mp hy with hyA | hyB
  · exact hA hxA hyA hNe hAdj
  · exact hMiss x hxA y hyB hAdj
  · exact hMiss y hyA x hxB hAdj.symm
  · exact hB hxB hyB hNe hAdj

/-- If exactly five eight-spoke highs are present, no degree-ten high can have
bare degree ten: its seven high bare neighbors together with the five isolated
highs form an independent twelve-set. -/
theorem rank_eleven_five_eights_excludes_degree_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let S := bareRow G p ∩ H
  have hStar := rank_eleven_five_eights_degree_ten_exact_three_star
    c hH hAlpha hMany hpH hp10
  have hpNotU : p ∉ U := by
    intro hpU
    have hp8 := (mem_filter.mp hpU).2
    have hpExact := rank_eleven_five_eights_grade_eight c hH hAlpha hMany hpH hp8
    omega
  have hScard : S.card = 7 := by
    have hCut := (bare_row_cut (G := G) (H := H) p).1
    change (bareRow G p ∩ H).card + spokes G H p = bareDegree G p at hCut
    rw [hStar.1, hp10] at hCut
    change (bareRow G p ∩ H).card = 7
    omega
  have hSInd : G.IsIndepSet S :=
    (TwelveHighUpper.bare_row_independent p).mono (inter_subset_left)
  have hUInd : G.IsIndepSet U := by
    intro u hu v hv huv hAdj
    have huH := (mem_filter.mp hu).1
    have hu8 := (mem_filter.mp hu).2
    exact rank_eleven_five_eights_no_ordinary_high_edge
      c hH hAlpha hMany huH hu8 (mem_filter.mp hv).1 hAdj
  have hCross : ∀ u ∈ U, ∀ s ∈ S, ¬ G.Adj u s := by
    intro u hu s hs hAdj
    have huH := (mem_filter.mp hu).1
    have hu8 := (mem_filter.mp hu).2
    exact rank_eleven_five_eights_no_ordinary_high_edge
      c hH hAlpha hMany huH hu8 (mem_inter.mp hs).2 hAdj
  have hDisj : Disjoint S U := by
    apply Finset.disjoint_left.mpr
    intro x hxS hxU
    have hxH := (mem_inter.mp hxS).2
    have hxBare : Bare G p x := (mem_filter.mp (mem_inter.mp hxS).1).2
    have hx8 := (mem_filter.mp hxU).2
    have hpEdge := hxBare.1
    exact rank_eleven_five_eights_no_ordinary_high_edge
      c hH hAlpha hMany hxH hx8 hpH hpEdge.symm
  have hUnionInd : G.IsIndepSet (S ∪ U : Finset (Fin 67)) :=
    independent_union_of_no_edges_rank11 hSInd hUInd
      (fun s hs u hu hAdj => hCross u hu s hs hAdj.symm)
  have hUnionCard : (S ∪ U).card = 12 := by
    rw [card_union_of_disjoint hDisj, hScard]
    simp [U, hMany, Nat.add_comm]
  have hBound := hUnionInd.card_le_indepNum
  rw [hUnionCard, hAlpha] at hBound
  omega

#print axioms rank_eleven_five_eights_excludes_degree_ten

end Erdos151.Order67
