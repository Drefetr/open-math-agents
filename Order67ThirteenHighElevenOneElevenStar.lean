import Order67ThirteenHighElevenOneGradeEleven

/-! A grade-eleven high's pure high row and its residual nonisolated class. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_grade_eleven_high_split
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11) :
    let U := isolates G H
    let S := H.filter (Bare G p)
    let X := H \ insert p U
    let W := X \ S
    p ∉ U ∧ S ⊆ X ∧ S.card + spokes G H p = 11 ∧
      W.card = spokes G H p ∧ G.IsIndepSet S ∧
      (∀ x ∈ H, G.Adj p x ↔ x ∈ S) := by
  intro U S X W
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hSp := rank_eleven_one_eight_grade_eleven_spokes_le_four c hH hAlpha hOne hp hp11
  have hpU : p ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hSub : S ⊆ X := by
    intro x hx
    obtain ⟨hxH,hpx⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨hxH,?_⟩
    intro h
    rcases mem_insert.mp h with he | hxU
    · exact hpx.1.ne he.symm
    · exact hIso x hxU p hp hpx.1.symm
  have hX : X.card = 11 := by
    rw [card_sdiff_of_subset (insert_subset hp isolates_subset),card_insert_of_notMem hpU,
      show U.card = 1 from hOne,hH]
  have hS : S.card + spokes G H p = 11 := by
    obtain ⟨hh,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [he,hp11] at hh
    exact hh
  have hW : W.card = spokes G H p := by
    have hh := card_sdiff_add_card_eq_card hSub
    change W.card + S.card = X.card at hh
    omega
  refine ⟨hpU,hSub,hS,hW,bareNeighbors_independent G H p,?_⟩
  intro x hx
  exact ⟨fun h => mem_filter.mpr ⟨hx,rank_eleven_grade_eleven_pure hAlpha hp11 x h⟩,
    fun h => (mem_filter.mp h).2.1⟩

#print axioms rank_eleven_one_eight_grade_eleven_high_split

open Classical in
theorem rank_eleven_one_eight_star_bare_high_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hx : x ∈ H.filter (Bare G p)) :
    bareContacts G H x ≤ 1 + spokes G H p := by
  let U := isolates G H
  let S := H.filter (Bare G p)
  let X := H \ insert p U
  let W := X \ S
  obtain ⟨_,_,_,hW,hInd,_⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change W.card = spokes G H p at hW
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hSub : H.filter (Bare G x) ⊆ insert p W := by
    intro y hy
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    by_cases hyp : y = p
    · exact mem_insert.mpr (Or.inl hyp)
    · have hxH := (mem_filter.mp hx).1
      have hyU : y ∉ U := fun hyU => hIso y hyU x hxH hxy.1.symm
      have hyS : y ∉ S := fun hyS => hInd hx hyS hxy.1.ne hxy.1
      have hyX : y ∈ X := mem_sdiff.mpr ⟨hyH,fun h => (mem_insert.mp h).elim hyp hyU⟩
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨hyX,hyS⟩)
  have hh := (card_le_card hSub).trans (card_insert_le p W)
  change bareContacts G H x ≤ W.card + 1 at hh
  omega

#print axioms rank_eleven_one_eight_star_bare_high_count
end Erdos151.Order67
