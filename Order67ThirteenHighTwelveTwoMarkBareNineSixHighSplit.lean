import Order67ThirteenHighTwelveTwoMarkBareNineRetainsHighs

/-! Six high slots are exactly the two hubs, two marks and two old spokes. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem bare_nine_eleven_six_high_exact_split
    {G : SimpleGraph (Fin 67)} {H A M : Finset (Fin 67)} {u : Fin 67}
    (e : Endpoint G H (bareRow G u)) (hu7 : spokes G H u = 7)
    (hu9 : bareDegree G u = 9) (hn : e.J.card = 11) (hw : e.width = 6)
    (hA : A ⊆ e.J ∩ H) (hM : M ⊆ e.J ∩ H)
    (hA2 : A.card = 2) (hM2 : M.card = 2)
    (hAM : Disjoint A M) (hAB : Disjoint A (bareRow G u ∩ H))
    (hMB : Disjoint M (bareRow G u ∩ H)) :
    e.J ∩ H = (A ∪ M) ∪ (bareRow G u ∩ H) := by
  let B := bareRow G u ∩ H
  have hB2 : B.card = 2 := by
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change B.card + spokes G H u = bareDegree G u at hCut
    omega
  have hB : B ⊆ e.J ∩ H := by
    intro z hz
    exact mem_inter.mpr ⟨bare_nine_eleven_width_six_retains_highs e hu7 hu9 hn hw hz,
      (mem_inter.mp hz).2⟩
  have hDis : Disjoint (A ∪ M) B := by
    apply Finset.disjoint_left.mpr
    intro z hz hzb
    rcases mem_union.mp hz with ha | hm
    · exact (Finset.disjoint_left.mp hAB) ha hzb
    · exact (Finset.disjoint_left.mp hMB) hm hzb
  have hSub : (A ∪ M) ∪ B ⊆ e.J ∩ H := union_subset (union_subset hA hM) hB
  have hCard : ((A ∪ M) ∪ B).card = 6 := by
    rw [card_union_of_disjoint hDis,card_union_of_disjoint hAM,hA2,hM2,hB2]
  have hS : (e.J ∩ H).card = 6 := hw
  exact (eq_of_subset_of_card_le hSub (by omega)).symm

#print axioms bare_nine_eleven_six_high_exact_split
end Erdos151.Order67.AfterIsolation
