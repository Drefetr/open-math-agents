import Order67ThirteenHighTwelveAfterIsolationNearMarked

/-! Four marks: every width-two near-marked terminal has order at least ten, with a tight order-ten profile. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint exists_endpoint)
open TwelveHighUpper (omitted_of_positive_low_contacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}

theorem four_marks_near_width_two_terminal_profile
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hTop : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hm : (H.filter fun x => spokes G H x = 8).card = 4)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hWidth : (I ∩ H).card ≤ 2)
    (hSeven : 7 ≤ bareContacts G (I \ H) u) :
    ∃ e : Endpoint G H I, 10 ≤ e.J.card ∧ e.marks.card = 4 ∧
      16 ≤ e.J.card + e.retainedLow u ∧ e.width ≤ 2 + 2 * e.steps ∧
      (e.J.card = 10 → e.markCount = 1 ∧ e.width = 4 ∧ e.retainedLow u = 6 ∧
        e.totalContacts u = 6 ∧ e.raw = 67 ∧ 3 ≤ e.deficit ∧ e.deficit ≤ 4 ∧ e.lowExcess = 0) := by
  obtain ⟨e⟩ := exists_endpoint (H := H) hI
  have hSize := e.size
  have hGrow := e.high_growth
  have hWidthE : e.width ≤ 2 + 2 * e.steps := by omega
  let L := (I \ H).filter (Bare G u)
  have hKeep := e.retains_contacts L ((filter_subset _ _).trans sdiff_subset)
  have hRetLe : (L ∩ e.J).card ≤ e.retainedLow u := by
    apply card_le_card
    intro l hl
    obtain ⟨hlL,hlJ⟩ := mem_inter.mp hl
    obtain ⟨hlLow,hul⟩ := mem_filter.mp hlL
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hlJ,(mem_sdiff.mp hlLow).2⟩,hul⟩
  change 7 ≤ L.card at hSeven
  have hRet : 16 ≤ e.J.card + e.retainedLow u := by omega
  have hN : 9 ≤ e.J.card := by omega
  have hNmax := e.independent.card_le_indepNum.trans_eq hAlpha
  have huJ : u ∉ e.J := omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow u
    omega)
  have hIso (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8) : bareContacts G H x = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun y hy =>
      (h.1 x hx hx8).1 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1)
  have hBudget := e.isolated_budget ctx hH hIso huH huJ
  rw [if_pos hu8] at hBudget
  have hRoot := e.raw_root_floor ctx huH huJ
  have hRetTotal : e.retainedLow u ≤ e.totalContacts u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hWeighted := future_probe_bound e.J h (marked_grade h) (ctx.raw_partition_bound e.J)
  have hFilter : (e.J ∩ H).filter (fun x => spokes G H x = 8) = e.J ∩ e.marks := by
    ext x
    simp [Endpoint.marks,and_assoc]
  rw [hFilter] at hWeighted
  change 3 * e.raw + 3 * e.markCount ≤ 15 * e.J.card + 12 * e.width + 2 * e.deficit at hWeighted
  let S := e.J ∩ H
  let w (x : Fin 67) := if spokes G H x = 8 then 2 else 0
  have hEach (x : Fin 67) (hx : x ∈ S) : bareDegree G x + w x ≤ 10 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hc : spokes G H x = 8
    · have hg := marked_grade h x hxH hc
      simp [w,hc,hg]
    · simpa [w,hc] using hTop x hxH
  have hHighSum := sum_le_sum hEach
  have hwSum : (∑ x ∈ S, w x) = 2 * e.markCount := by
    dsimp [w]
    rw [← sum_filter,hFilter,sum_const,smul_eq_mul]
    change e.markCount * 2 = 2 * e.markCount
    omega
  rw [sum_add_distrib,hwSum,sum_const,smul_eq_mul] at hHighSum
  have hRawBase := ctx.raw_partition_bound e.J
  change e.raw ≤ 5 * (e.J \ H).card + ∑ x ∈ S, bareDegree G x at hRawBase
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hWcap : e.raw + 2 * e.markCount ≤ 5 * e.J.card + 5 * e.width := by
    change (∑ x ∈ S, bareDegree G x) + 2 * e.markCount ≤ S.card * 10 at hHighSum
    have hS : S.card = e.width := rfl
    omega
  have hmE : e.marks.card = 4 := hm
  have hCases := e.floor_cases hN hAlpha
  have hN10 : 10 ≤ e.J.card := by
    rcases hCases with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega
  refine ⟨e,hN10,hmE,hRet,hWidthE,?_⟩
  intro hn10
  have hf : e.floor = 63 := by simp [Endpoint.floor,hn10]
  omega

#print axioms four_marks_near_width_two_terminal_profile
end Erdos151.Order67.AfterIsolation
