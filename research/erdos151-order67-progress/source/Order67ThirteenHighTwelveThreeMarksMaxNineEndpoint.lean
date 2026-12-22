import Order67ThirteenHighTwelveAfterIsolationNineSeven
import Order67ThirteenHighTwelveAfterIsolation

/-! A (9,7) root at three marks with maximum grade nine forces a twelve-probe on eight highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem three_marks_max_nine_nine_seven_endpoint
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9) (hxH : x ∈ H)
    (hx9 : bareDegree G x = 9) (hx7 : spokes G H x = 7) :
    ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ bareRow G x ∩ H ⊆ e.J ∧
      e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
      e.deficit + e.lowExcess ≤ 1 ∧ e.raw ≤ 89 := by
  have hIso (z : Fin 67) (hzH : z ∈ H) (hz8 : spokes G H z = 8) : bareContacts G H z = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun t ht =>
      (h.1 z hzH hz8).1 t (mem_filter.mp ht).1 (mem_filter.mp ht).2.1)
  have hTop (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 10 := (hCap z hz).trans (by decide)
  have hGrade (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 9 + (7-spokes G H z) :=
    (hCap z hz).trans (Nat.le_add_right _ _)
  have hNoTen : (H.filter fun z => bareDegree G z = 10) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    have hh := hCap z hz'
    omega
  obtain ⟨e,hxJ,hKeep,hCase⟩ :=
    nine_seven_endpoint ctx hH hAlpha hIso (Or.inr hm) hGrade hTop
      (by rw [hNoTen,card_empty]; omega) hxH hx9 hx7
  have hSelectedNoTen : ((e.J ∩ H).filter fun z => bareDegree G z = 10).card = 0 := by
    have hSub : (e.J ∩ H).filter (fun z => bareDegree G z = 10) ⊆ H.filter (fun z => bareDegree G z = 10) :=
      filter_subset_filter _ inter_subset_right
    rw [hNoTen] at hSub
    exact card_eq_zero.mpr (subset_empty.mp hSub)
  have hE : e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.deficit + e.lowExcess ≤ 1 := by
    have hM : e.marks.card = 3 := hm
    rcases hCase with h11 | h12 <;> omega
  have hRaw := (e.raw_with_grade_ten_count ctx (marked_grade h) hTop hGrade).1
  rw [hSelectedNoTen] at hRaw
  obtain ⟨hSize,_,hRet,_⟩ := e.bare_row_bounds
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hRetCap : e.retainedLow x ≤ (e.J \ H).card := card_filter_le _ _
  refine ⟨e,hxJ,hKeep,hE.1,hE.2.1,hE.2.2.1,?_,hE.2.2.2,?_⟩ <;> omega

#print axioms three_marks_max_nine_nine_seven_endpoint
end Erdos151.Order67.AfterIsolation
