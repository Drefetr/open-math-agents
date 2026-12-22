import Order67ThirteenHighTwelveThreeMarksMaxNinePure

/-! Two isolated marks and grade at most ten force low-purity of every (9,7) high. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint exists_endpoint)
open TwelveHighUpper (bare_row_independent bare_row_card omitted_of_positive_low_contacts)
open scoped Classical

theorem two_marks_grade_ten_nine_seven_low_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x t : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 2)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hxH : x ∈ H) (hx9 : bareDegree G x = 9) (hx7 : spokes G H x = 7)
    (htH : t ∉ H) (hxt : G.Adj x t) : Bare G x t := by
  by_contra hNot
  let A := bareRow G x
  let I := insert t A
  have htA : t ∉ A := fun ht => hNot (mem_filter.mp ht).2
  have hAind : G.IsIndepSet A := bare_row_independent x
  have hIind : G.IsIndepSet I := indep_insert_of_misses hAind (fun z hz htz =>
    (mem_filter.mp hz).2.2 ⟨t,hxt.symm,htz⟩)
  have hAcard : A.card = 9 := by change (bareRow G x).card = 9; rw [bare_row_card,hx9]
  have hIcard : I.card = 10 := by change (insert t A).card = 10; rw [card_insert_of_notMem htA,hAcard]
  have hAHigh : (A ∩ H).card = 2 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
    change (A ∩ H).card + spokes G H x = bareDegree G x at hc
    omega
  have hIHigh : (I ∩ H).card = 2 := by
    have hEq : I ∩ H = A ∩ H := by ext z; simp [I,htH]
    rw [hEq,hAHigh]
  let L := A \ H
  have hLcard : L.card = 7 := by
    have hp := card_sdiff_add_card_inter A H
    change L.card + (A ∩ H).card = A.card at hp
    omega
  have hLsub : L ⊆ I := fun z hz => mem_insert_of_mem (mem_sdiff.mp hz).1
  obtain ⟨e⟩ := exists_endpoint (H := H) hIind
  have hSize := e.size
  have hMax := e.independent.card_le_indepNum.trans_eq ha
  have hWidth := e.high_growth
  have hKeepL := e.retains_contacts L hLsub
  have hRetInc : (L ∩ e.J).card ≤ e.retainedLow x := card_le_card (fun z hz => by
    obtain ⟨hzL,hzJ⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzJ,(mem_sdiff.mp hzL).2⟩,
      (mem_filter.mp (mem_sdiff.mp hzL).1).2⟩)
  have hKeepA := e.retains_contacts A (subset_insert _ _)
  have hTotInc : (A ∩ e.J).card ≤ e.totalContacts x := card_le_card (fun z hz =>
    mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩)
  have hxJ : x ∉ e.J := omitted_of_positive_low_contacts e.independent (by
    change 0 < e.retainedLow x
    omega)
  have hIso (z : Fin 67) (hzH : z ∈ H) (hz8 : spokes G H z = 8) : bareContacts G H z = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun v hv =>
      (h.1 z hzH hz8).1 v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1)
  have hBudget := e.isolated_budget ctx hH hIso hxH hxJ
  have hx8 : spokes G H x ≠ 8 := by omega
  rw [if_neg hx8] at hBudget
  have hMarks : e.marks.card = 2 := hm
  have hMarkCap : e.markCount ≤ 2 := by
    have hh := card_le_card (inter_subset_right : e.J ∩ e.marks ⊆ e.marks)
    change e.markCount ≤ e.marks.card at hh
    omega
  have hHigh := sum_le_sum (s := e.J ∩ H) (fun z hz => hCap z (mem_inter.mp hz).2)
  simp only [sum_const,smul_eq_mul] at hHigh
  have hWidthEq : (e.J ∩ H).card = e.width := rfl
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + _ at hRaw
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hSimple : e.raw ≤ 5*e.J.card + 5*e.width := by omega
  have hRoot := e.raw_root_floor ctx hxH hxJ
  have hFloor := e.floor_cases (by omega) ha
  rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega

#print axioms two_marks_grade_ten_nine_seven_low_pure
end Erdos151.Order67.AfterIsolation
