import Order67ThirteenHighElevenZeroGradeEightNarrow
import Order67NormalForm

/-! A grade-eight high with at least six low spokes is pure at independence eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_grade_eight_six_spokes_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hu8 : bareDegree G u = 8) (hu6 : 6 ≤ spokes G H u) : PureAt G u := by
  intro v huv
  by_contra hn
  let A := bareRow G u
  let I := insert v A
  have hvA : v ∉ A := fun h => hn (mem_filter.mp h).2
  have hA8 : A.card = 8 := (TwelveHighUpper.bare_row_card u).trans hu8
  have hI9 : I.card = 9 := by rw [card_insert_of_notMem hvA,hA8]
  have hI : G.IsIndepSet I := indep_insert_of_misses (TwelveHighUpper.bare_row_independent u)
    (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,huv.symm,hvx⟩)
  have hAhi : (A ∩ H).card ≤ 2 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hSub : I ∩ H ⊆ insert v (A ∩ H) := by
    intro x hx
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxI with rfl | hxA
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hxA,hxH⟩)
  have ht := (card_le_card hSub).trans (card_insert_le v (A ∩ H))
  have hCont : 8 ≤ bareContacts G I u := hA8 ▸ card_le_card (fun x hx =>
    mem_filter.mpr ⟨mem_insert_of_mem hx,(mem_filter.mp hx).2⟩)
  exact rank_eleven_grade_eight_narrow_start_impossible (u := u) c hAlpha hGrade hI (by omega) (by omega) (by omega)

#print axioms rank_eleven_grade_eight_six_spokes_pure
end Erdos151.Order67
