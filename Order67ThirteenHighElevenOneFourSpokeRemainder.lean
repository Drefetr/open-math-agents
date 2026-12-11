import Order67ThirteenHighElevenOneFourSpokeRows

/-! Bounds on the four highs outside the bare star and the single isolate. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_four_spoke_remainder
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp4 : spokes G H p = 4) :
    let S := H.filter (Bare G p)
    let W := (H \ insert p (isolates G H)) \ S
    W.card = 4 ∧ ∀ x ∈ W, bareContacts G S x ≤ 2 ∧
      bareContacts G H x = bareContacts G S x + bareContacts G W x ∧ bareDegree G x ≤ 10 := by
  intro S W
  let U := isolates G H
  let X := H \ insert p U
  obtain ⟨_,hSX,_,hW,_,hAdj⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change W.card = spokes G H p at hW
  rw [hp4] at hW
  obtain ⟨_,hSat⟩ := rank_eleven_one_eight_four_spoke_eleven_rows c hH hAlpha hOne hp hp11 hp4
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  refine ⟨hW,?_⟩
  intro x hx
  obtain ⟨hxX,hxS⟩ := mem_sdiff.mp hx
  obtain ⟨hxH,hxOut⟩ := mem_sdiff.mp hxX
  have hxp : x ≠ p := fun h => hxOut (mem_insert.mpr (Or.inl h))
  have hxB : x ∉ bareRow G p := fun h => hxS (mem_filter.mpr ⟨hxH,(mem_filter.mp h).2⟩)
  have hSup : S ⊆ bareRow G p := fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩
  have h2 := (card_le_card (filter_subset_filter (Bare G x) hSup)).trans (hSat x hxB hxp)
  change bareContacts G S x ≤ 2 at h2
  have hOutside : H.filter (Bare G x) = X.filter (Bare G x) := by
    ext y
    simp only [mem_filter]
    refine ⟨fun ⟨hyH,hxy⟩ => ⟨mem_sdiff.mpr ⟨hyH,?_⟩,hxy⟩,
      fun ⟨hyX,hxy⟩ => ⟨(mem_sdiff.mp hyX).1,hxy⟩⟩
    intro hy
    rcases mem_insert.mp hy with h | h
    · subst y
      exact hxS ((hAdj x hxH).mp hxy.1.symm)
    · exact hIso y h x hxH hxy.1.symm
  have he : X ∩ S = S := inter_eq_right.mpr hSX
  have hPart := bareContacts_partition (G := G) (I := X) (H := S) x
  rw [he] at hPart
  change bareContacts G W x + bareContacts G S x = bareContacts G X x at hPart
  have hEq : bareContacts G H x = bareContacts G S x + bareContacts G W x := by
    unfold bareContacts at hPart ⊢
    rw [hOutside,←hPart,Nat.add_comm]
  have hW3 : bareContacts G W x ≤ 3 := by
    have hSub : W.filter (Bare G x) ⊆ W.erase x := fun y hy =>
      mem_erase.mpr ⟨(mem_filter.mp hy).2.1.ne.symm,(mem_filter.mp hy).1⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem hx,hW] at hh
    exact hh
  have hMax := (bare_degree_le_independence_number G x).trans_eq hAlpha
  have hGrade : bareDegree G x ≤ 10 := by
    by_contra! h
    have hx11 : bareDegree G x = 11 := by omega
    have hc := rank_eleven_one_eight_grade_eleven_spokes_le_four c hH hAlpha hOne hxH hx11
    obtain ⟨hh,hh'⟩ := bare_row_cut (G := G) (H := H) x
    rw [hh'] at hh
    change bareContacts G H x + spokes G H x = bareDegree G x at hh
    omega
  exact ⟨h2,hEq,hGrade⟩

#print axioms rank_eleven_one_eight_four_spoke_remainder
end Erdos151.Order67
