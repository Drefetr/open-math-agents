import Order67ThirteenHighElevenFiveEightPair

/-! Exact bare degree of an eight-spoke high in the five-hub branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
/-- With exactly five eight-spoke highs, each has no bare high contacts and
therefore has bare degree exactly eight. -/
theorem rank_eleven_five_eights_grade_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) : bareDegree G u = 8 := by
  have hNoBare : ∀ v ∈ H, ¬ Bare G u v := by
    intro v hvH hbare
    exact rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      huH hu8 hvH hbare.1
  have hEmpty : H.filter (Bare G u) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    exact hNoBare v (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have hContacts : bareContacts G H u = 0 := by
    unfold bareContacts
    rw [hEmpty]
    simp
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hCut2 := (bare_row_cut (G := G) (H := H) u).2
  change (bareRow G u ∩ H).card = bareContacts G H u at hCut2
  omega

#print axioms rank_eleven_five_eights_grade_eight

end Erdos151.Order67
