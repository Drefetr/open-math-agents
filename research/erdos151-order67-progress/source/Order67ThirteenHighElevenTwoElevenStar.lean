import Order67ThirteenHighElevenTwoGradeEleven

/-! A grade-eleven high's pure high row and its residual nonisolated class. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_two_eights_grade_eleven_high_split
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hp : p ∈ H) (hp11 : bareDegree G p = 11) :
    let U := isolates G H
    let S := H.filter (Bare G p)
    let X := H \ insert p U
    let W := X \ S
    p ∉ U ∧ S ⊆ X ∧ S.card + spokes G H p = 11 ∧
      W.card + 1 = spokes G H p ∧ G.IsIndepSet S ∧
      (∀ x ∈ H, G.Adj p x ↔ x ∈ S) := by
  intro U S X W
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  have hSp := rank_eleven_two_eights_grade_eleven_spokes c hH hAlpha hTwo hp hp11
  have hpU : p ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hSub : S ⊆ X := by
    intro x hx
    obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨hxH,?_⟩
    intro h
    rcases mem_insert.mp h with he | hxU
    · exact hpx.1.ne he.symm
    · exact hIso x hxU p hp hpx.1.symm
  have hX : X.card = 10 := by
    rw [card_sdiff_of_subset (insert_subset hp isolates_subset),card_insert_of_notMem hpU,
      show U.card = 2 from hTwo,hH]
  have hS : S.card + spokes G H p = 11 := by
    obtain ⟨hh,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [he,hp11] at hh
    exact hh
  have hW : W.card + 1 = spokes G H p := by
    have hh := card_sdiff_add_card_eq_card hSub
    change W.card + S.card = X.card at hh
    omega
  refine ⟨hpU,hSub,hS,hW,bareNeighbors_independent G H p,?_⟩
  intro x hx
  exact ⟨fun h => mem_filter.mpr ⟨hx,rank_eleven_grade_eleven_pure hAlpha hp11 x h⟩,
    fun h => (mem_filter.mp h).2.1⟩

#print axioms rank_eleven_two_eights_grade_eleven_high_split
end Erdos151.Order67
