import Order67ThirteenHighElevenTwoElevenStar

/-! A grade-eleven high can coexist only with the isolates and its omitted class. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_two_eights_grade_eleven_coexistence
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hJ : G.IsIndepSet J) (hpJ : p ∈ J) :
    let U := isolates G H
    let W := (H \ insert p U) \ H.filter (Bare G p)
    ((J ∩ H) \ U) ⊆ insert p W ∧
      (J ∩ H).card ≤ spokes G H p + (J ∩ U).card := by
  intro U W
  obtain ⟨hpU,_,_,hW,_,hAdj⟩ := rank_eleven_two_eights_grade_eleven_high_split c hH hAlpha hTwo hp hp11
  change W.card + 1 = spokes G H p at hW
  have hSub : ((J ∩ H) \ U) ⊆ insert p W := by
    intro x hx
    obtain ⟨⟨hxJ,hxH⟩,hxU⟩ := (mem_sdiff.mp hx).imp_left mem_inter.mp
    by_cases hxp : x = p
    · exact mem_insert.mpr (Or.inl hxp)
    · refine mem_insert_of_mem (mem_sdiff.mpr ⟨?_,?_⟩)
      · exact mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxU⟩
      · intro h
        exact hJ hpJ hxJ (fun e => hxp e.symm) ((hAdj x hxH).2 h)
  refine ⟨hSub,?_⟩
  have hI : (J ∩ H) ∩ U = J ∩ U := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,isolates_subset h.2⟩,h.2⟩⟩
  have hPart := card_sdiff_add_card_inter (J ∩ H) U
  rw [hI] at hPart
  have hl := (card_le_card hSub).trans (card_insert_le p W)
  omega

#print axioms rank_eleven_two_eights_grade_eleven_coexistence
end Erdos151.Order67
