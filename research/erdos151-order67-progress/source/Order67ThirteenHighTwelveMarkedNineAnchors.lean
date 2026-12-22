import Order67ThirteenHighTwelveMarkedRowWidths

/-! Each marked eight-row demands several genuine grade-nine highs if the maximum bare grade is at most nine. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem marked_row_grade_nine_anchors {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9) {x : Fin 67} (hxH : x ∈ H) (hx8 : spokes G H x = 8)
    (e : Endpoint G H (bareRow G x)) :
    let A := (e.J ∩ H).filter (fun z => bareDegree G z = 9)
    (e.J.card = 11 ∧ e.width = 6 ∧ 4 ≤ A.card) ∨
      (e.J.card = 12 ∧ 3 ≤ e.marks.card ∧ 7 ≤ e.width ∧ 2 ≤ A.card) := by
  intro A
  have hxg := marked_grade h x hxH hx8
  obtain ⟨h9,h12,_,hxJ,_,_,_,_,_⟩ := e.bare_row_support_bounds ctx hH ha hHigh hxH (by omega)
  obtain ⟨hSize,hW,hLow,hT⟩ := e.bare_row_bounds
  have hRoot := e.raw_root_floor ctx hxH hxJ
  have hRaw := ctx.raw_partition_bound e.J
  have hTerm (z : Fin 67) (hz : z ∈ e.J ∩ H) : bareDegree G z ≤ 8+(if bareDegree G z = 9 then 1 else 0) := by
    have ht := hCap z (mem_inter.mp hz).2
    split <;> omega
  have hSum := sum_le_sum hTerm
  rw [sum_add_distrib,sum_const,← sum_filter,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hSum
  change (∑ z ∈ e.J ∩ H, bareDegree G z) ≤ e.width*8 + A.card at hSum
  change e.raw ≤ 5*(e.J \ H).card + _ at hRaw
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card+e.width=e.J.card at hPart
  have hA : A.card ≤ e.width := card_le_card (filter_subset _ _)
  have hSmall := fun hm => (marked_row_small_count_width ctx hH ha hHigh h hxH hx8 e hm).1
  rcases e.floor_cases h9 ha with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩
  · omega
  · omega
  · left
    exact ⟨hn,by omega,by omega⟩
  · right
    have hm : 3 ≤ e.marks.card := by
      by_contra! hh
      rcases hSmall (by omega) with h0 | h0 | h0 <;> omega
    exact ⟨hn,hm,by omega,by omega⟩

theorem positive_marks_force_grade_at_least_nine {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H)
    (hm : 1 ≤ (H.filter (fun z => spokes G H z = 8)).card) : ∃ z ∈ H, 9 ≤ bareDegree G z := by
  by_contra! hCap
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (H.filter (fun z => spokes G H z = 8)).card by omega)
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) x)
  let A := (e.J ∩ H).filter (fun z => bareDegree G z = 9)
  have he := marked_row_grade_nine_anchors ctx hH ha hHigh h (fun z hz => (hCap z hz).le)
    (mem_filter.mp hx).1 (mem_filter.mp hx).2 e
  have hp : 0 < A.card := by
    rcases he with ⟨_,_,hh⟩ | ⟨_,_,_,hh⟩
    · exact lt_of_lt_of_le (by decide : 0 < 4) hh
    · exact lt_of_lt_of_le (by decide : 0 < 2) hh
  obtain ⟨z,hz⟩ := card_pos.mp hp
  obtain ⟨hzJ,hz9⟩ := mem_filter.mp hz
  exact (Nat.ne_of_lt (hCap z (mem_inter.mp hzJ).2)) hz9

#print axioms marked_row_grade_nine_anchors
#print axioms positive_marks_force_grade_at_least_nine
end Erdos151.Order67.AfterIsolation
