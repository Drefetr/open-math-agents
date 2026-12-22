import Order67ThirteenHighTwelveAfterIsolationNineSeven
import Order67ThirteenHighTwelveAfterIsolation

/-! A three-mark all-(9,7) component forces a saturated maximum probe. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem three_marks_all_nine_seven_root_endpoint
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8) :
    ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧ bareRow G x ∩ H ⊆ e.J ∧
      e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
      e.deficit = 0 ∧ e.lowExcess ≤ 1 ∧ e.raw ≤ 89 := by
  have hxRow := hRows x hxH hx8
  have hIso (z : Fin 67) (hzH : z ∈ H) (hz8 : spokes G H z = 8) : bareContacts G H z = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun t ht =>
      (h.1 z hzH hz8).1 t (mem_filter.mp ht).1 (mem_filter.mp ht).2.1)
  have hTop (z : Fin 67) (hzH : z ∈ H) : bareDegree G z ≤ 10 := by
    by_cases hz8 : spokes G H z = 8
    · have hh := marked_grade h z hzH hz8
      omega
    · have hh := hRows z hzH hz8
      omega
  have hGrade (z : Fin 67) (hzH : z ∈ H) : bareDegree G z ≤ 9 + (7 - spokes G H z) := by
    by_cases hz8 : spokes G H z = 8
    · simp [hz8,marked_grade h z hzH hz8]
    · obtain ⟨hz9,hz7⟩ := hRows z hzH hz8
      simp [hz9,hz7]
  have hNoTen : (H.filter fun z => bareDegree G z = 10) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hzH,hz10⟩ := mem_filter.mp hz
    by_cases hz8 : spokes G H z = 8
    · have hh := marked_grade h z hzH hz8
      omega
    · have hh := (hRows z hzH hz8).1
      omega
  obtain ⟨e,hxJ,hKeep,hCase⟩ :=
    nine_seven_endpoint ctx hH hAlpha hIso (Or.inr hm) hGrade hTop
      (by rw [hNoTen,card_empty]; omega) hxH hxRow.1 hxRow.2
  have hSelectedNoTen : ((e.J ∩ H).filter fun z => bareDegree G z = 10).card = 0 := by
    have hSub : (e.J ∩ H).filter (fun z => bareDegree G z = 10) ⊆ H.filter (fun z => bareDegree G z = 10) :=
      filter_subset_filter _ inter_subset_right
    rw [hNoTen] at hSub
    exact card_eq_zero.mpr (subset_empty.mp hSub)
  have hE : e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.lowExcess ≤ 1 := by
    have hM : e.marks.card = 3 := hm
    rcases hCase with h11 | h12 <;> omega
  have hDef : e.deficit = 0 := by
    apply sum_eq_zero
    intro z hz
    have hzH := (mem_inter.mp hz).2
    by_cases hz8 : spokes G H z = 8
    · simp [hz8]
    · have hz7 := (hRows z hzH hz8).2
      simp [hz7]
  have hDisc (z : Fin 67) (hzH : z ∈ H) :
      bareDegree G z + (if spokes G H z = 8 then 1 else 0) ≤ 9 + (7 - spokes G H z) := by
    by_cases hz8 : spokes G H z = 8
    · simp [hz8,marked_grade h z hzH hz8]
    · have hh := hGrade z hzH
      simpa [hz8] using hh
  have hRaw := (e.discounted_raw ctx hDisc).1
  obtain ⟨hSize,_,hRet,_⟩ := e.bare_row_bounds
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hRetCap : e.retainedLow x ≤ (e.J \ H).card := card_filter_le _ _
  refine ⟨e,hxJ,hKeep,hE.1,hE.2.1,hE.2.2.1,?_,hDef,hE.2.2.2,?_⟩ <;> omega

#print axioms three_marks_all_nine_seven_root_endpoint
end Erdos151.Order67.AfterIsolation
