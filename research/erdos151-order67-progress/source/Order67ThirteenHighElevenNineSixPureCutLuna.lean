import Order67ThirteenHighElevenRetainedLow

/-! Purity of a (9,6) high using only the grade-nine spoke cutoff. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

theorem rank_eleven_grade_nine_six_spoke_pure_of_cut
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (cut : SixSpokesAboveEight G)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6) :
    PureAt G u := by
  intro v hv
  by_contra hNotBare
  let A := bareRow G u
  let I := insert v A
  have hvA : v ∉ A := fun h => hNotBare (mem_filter.mp h).2
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hI10 : I.card = 10 := by rw [card_insert_of_notMem hvA,hA9]
  have hI : G.IsIndepSet I := indep_insert_of_misses
    (TwelveHighUpper.bare_row_independent u)
    (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,hv.symm,hvx⟩)
  have hALow : (A \ H).card = 6 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
    have hPart := card_sdiff_add_card_inter A H
    omega
  have hLow : 6 ≤ bareContacts G (I \ H) u := by
    have hALowLe : 6 ≤ (A \ H).card := by omega
    apply le_trans hALowLe
    apply card_le_card
    intro x hx
    obtain ⟨hxA,hxH⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨subset_insert _ _ hxA,hxH⟩,
      (mem_filter.mp hxA).2⟩
  have hLocal := (ElevenSlack.ten_low_cap c hH hAlpha cut hI hI10 hu).2 hLow
  have hf : 63 ≤ effective G I :=
    effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hContacts : 9 ≤ bareContacts G I u := by
    have hA9Le : 9 ≤ A.card := by omega
    unfold bareContacts
    apply le_trans hA9Le
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨subset_insert _ _ hx,(mem_filter.mp hx).2⟩
  have hCost := ElevenSlack.retained_cost c hH hAlpha cut hI hu
  omega

#print axioms rank_eleven_grade_nine_six_spoke_pure_of_cut
end Erdos151.Order67
