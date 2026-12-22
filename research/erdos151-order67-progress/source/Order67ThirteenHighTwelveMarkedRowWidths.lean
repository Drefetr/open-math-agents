import Order67ThirteenHighTwelveThreeMarkMaximumWidth
import Order67ThirteenHighTwelveBareSupport

/-! At one or two marks every enlargement of a marked row that reaches a local endpoint attains the maximal high width. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem marked_row_small_count_width {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (hHigh : ∀ z ∈ H, 5 ≤ bareDegree G z) (h : Conclusion G H)
    {x : Fin 67} (hxH : x ∈ H) (hx8 : spokes G H x = 8)
    (e : Endpoint G H (bareRow G x)) (hm : e.marks.card ≤ 2) :
    ((e.J.card = 9 ∧ e.width = 2) ∨ (e.J.card = 10 ∧ e.width = 4) ∨
      (e.J.card = 11 ∧ e.width = 6)) ∧
    e.retainedLow x + e.J.card = 16 ∧ (∀ l ∈ e.J \ H, Bare G x l) := by
  have hxg := marked_grade h x hxH hx8
  obtain ⟨hn9,hn12,_,hxJ,_,_,_,_,_⟩ := e.bare_row_support_bounds ctx hH ha hHigh hxH (by omega)
  obtain ⟨hSize,hWidth,hKeep,hTotal⟩ := e.bare_row_bounds
  have hIso (z : Fin 67) (hz : z ∈ H) (hc : spokes G H z = 8) : bareContacts G H z = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun y hy =>
      (h.1 z hz hc).1 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1))
  have hCost := e.isolated_budget ctx hH hIso hxH hxJ
  rw [if_pos hx8] at hCost
  have hEx := e.raw_root_floor ctx hxH hxJ
  have hFut := future_probe_bound e.J h (marked_grade h) (ctx.raw_partition_bound e.J)
  have hFilter : (e.J ∩ H).filter (fun z => spokes G H z = 8) = e.J ∩ e.marks := by
    ext z
    simp [Endpoint.marks,and_assoc]
  rw [hFilter] at hFut
  change 3*e.raw+3*e.markCount ≤ 15*e.J.card+12*e.width+2*e.deficit at hFut
  have hCoarse := independent_bare_sum_high_low_cap ctx.lowGrade (I := e.J) (r := 11)
    (fun z hz => (h.2 z (mem_inter.mp hz).2).1)
  change e.raw ≤ 5*(e.J \ H).card+11*e.width at hCoarse
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card+e.width=e.J.card at hPart
  have hxM : x ∈ e.marks := mem_filter.mpr ⟨hxH,hx8⟩
  have hO : x ∈ e.marks \ e.J := mem_sdiff.mpr ⟨hxM,hxJ⟩
  have hC := card_sdiff_add_card_inter e.marks e.J
  rw [inter_comm] at hC
  change (e.marks \ e.J).card+e.markCount=e.marks.card at hC
  have hp := card_pos.mpr ⟨x,hO⟩
  have hL : e.retainedLow x ≤ (e.J \ H).card := card_le_card (filter_subset _ _)
  have hN : ((e.J.card = 9 ∧ e.width = 2) ∨ (e.J.card = 10 ∧ e.width = 4) ∨
      (e.J.card = 11 ∧ e.width = 6)) := by
    rcases e.floor_cases hn9 ha with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega
  have hEq : e.retainedLow x = (e.J \ H).card := by rcases hN with hN | hN | hN <;> omega
  have hSet : (e.J \ H).filter (Bare G x) = e.J \ H :=
    eq_of_subset_of_card_le (filter_subset _ _) hEq.ge
  refine ⟨hN,?_,fun l hl => (mem_filter.mp (hSet.symm ▸ hl)).2⟩
  rcases hN with hN | hN | hN <;> omega

#print axioms marked_row_small_count_width
end Erdos151.Order67.AfterIsolation
