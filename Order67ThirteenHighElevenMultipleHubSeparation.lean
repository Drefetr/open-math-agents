import Order67ThirteenHighElevenUniqueSmallHubAmbient
/-! Two grade-eleven highs cannot be joined by an ambient bare edge. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open Classical in
theorem rank_eleven_grade_eleven_highs_not_bare_adjacent
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) : ¬ Bare G p q := by
  intro hpq
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  have hp4 := rank_eleven_zero_eights_grade_eleven_spokes_le_four c hH hAlpha hZero hpH hp11
  have hq4 := rank_eleven_zero_eights_grade_eleven_spokes_le_four c hH hAlpha hZero hqH hq11
  have hS : S.card + spokes G H p = 11 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
  have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
  have hWCard : W.card + S.card + 1 = 13 := by
    dsimp [W]
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
    omega
  have hWle : W.card ≤ 5 := by omega
  have hqS : q ∈ S := mem_filter.mpr ⟨hqH,hpq⟩
  have hIndS : G.IsIndepSet S := by
    intro x hx y hy
    exact TwelveHighUpper.bare_row_independent (G := G) p
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩)
      (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2⟩)
  have hSub : H.filter (Bare G q) ⊆ insert p W := by
    intro x hx
    obtain ⟨hxH,hqx⟩ := mem_filter.mp hx
    by_cases hxp : x = p
    · exact mem_insert.mpr (Or.inl hxp)
    · have hxS : x ∉ S := fun hxS => hIndS hqS hxS hqx.1.ne hqx.1
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩
      exact mem_insert_of_mem hxW
  have hCount := (card_le_card hSub).trans (card_insert_le _ _)
  obtain ⟨hcut,hrow⟩ := bare_row_cut (G := G) (H := H) q
  rw [hrow] at hcut
  change (H.filter (Bare G q)).card + spokes G H q = bareDegree G q at hcut
  omega
open Classical in
theorem rank_eleven_grade_eleven_highs_independent
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11) :
    G.IsIndepSet (H.filter (fun x => bareDegree G x = 11)) := by
  intro p hp q hq hpq hadj
  obtain ⟨hpH,hp11⟩ := mem_filter.mp hp
  obtain ⟨hqH,hq11⟩ := mem_filter.mp hq
  have hbare := rank_eleven_grade_eleven_pure hAlpha hp11 q hadj
  exact rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hqH hq11 hbare
#print axioms rank_eleven_grade_eleven_highs_independent
open Classical in
theorem rank_eleven_grade_eleven_count_le_spokes_add_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) :
    (H.filter (fun x => bareDegree G x = 11)).card ≤ spokes G H p + 2 := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let M := H.filter (fun x => bareDegree G x = 11)
  have hS : S.card + spokes G H p = 11 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
  have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
  have hWCard : W.card + S.card + 1 = 13 := by
    dsimp [W]
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS]
    omega
  have hSub : M ⊆ insert p W := by
    intro x hx
    obtain ⟨hxH,hx11⟩ := mem_filter.mp hx
    by_cases hxp : x = p
    · exact mem_insert.mpr (Or.inl hxp)
    · have hxS : x ∉ S := by
        intro hxS
        exact rank_eleven_grade_eleven_highs_not_bare_adjacent
          c hH hAlpha hpH hp11 hxH hx11 (mem_filter.mp hxS).2
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxS⟩)
  have hh := (card_le_card hSub).trans (card_insert_le _ _)
  change M.card ≤ spokes G H p + 2
  omega
#print axioms rank_eleven_grade_eleven_count_le_spokes_add_two
#print axioms rank_eleven_grade_eleven_highs_not_bare_adjacent
end Erdos151.Order67
