import Order67ThirteenHighTwelveThreeMarksNineSevenRow

/-! In the all-(9,7) three-mark case every unmarked high is ordinary-pure. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint exists_endpoint)
open TwelveHighUpper (bare_row_independent bare_row_card omitted_of_positive_low_contacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem three_marks_all_nine_seven_unmarked_pure
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7)
    (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8) : PureAt G x := by
  obtain ⟨hx9,hx7⟩ := hRows x hxH hx8
  intro t hxt
  by_contra hNot
  let A := bareRow G x
  let I := insert t A
  have htA : t ∉ A := fun htA => hNot (mem_filter.mp htA).2
  have hAind : G.IsIndepSet A := bare_row_independent x
  have hIind : G.IsIndepSet I := indep_insert_of_misses hAind (fun z hz htz =>
    (mem_filter.mp hz).2.2 ⟨t,hxt.symm,htz⟩)
  have hAcard : A.card = 9 := by change (bareRow G x).card = 9; rw [bare_row_card,hx9]
  have hIcard : I.card = 10 := by change (insert t A).card = 10; rw [card_insert_of_notMem htA,hAcard]
  have hAdj (z : Fin 67) (hz : z ∈ I) : G.Adj x z := by
    rcases mem_insert.mp hz with rfl | hzA
    · exact hxt
    · exact (mem_filter.mp hzA).2.1
  let L := A \ H
  have hLcard : L.card = 7 := by
    have hp := card_sdiff_add_card_inter A H
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
    change (A ∩ H).card + spokes G H x = bareDegree G x at hc
    change L.card + (A ∩ H).card = A.card at hp
    omega
  have hLsub : L ⊆ I \ H := fun z hz =>
    mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  have hLowI := card_le_card hLsub
  have hIpart := card_sdiff_add_card_inter I H
  obtain ⟨e⟩ := exists_endpoint (H := H) hIind
  have hSize := e.size
  have hMax := e.independent.card_le_indepNum.trans_eq hAlpha
  have hWidth := e.high_growth
  have hFree : I ∩ e.marks = ∅ := eq_empty_iff_forall_notMem.mpr (fun z hz => by
    obtain ⟨hzI,hzM⟩ := mem_inter.mp hz
    exact (h.1 z (mem_filter.mp hzM).1 (mem_filter.mp hzM).2).1 x hxH (hAdj z hzI).symm)
  have hMarkGrowth := enlargement_chain_high_count (H := e.marks) e.chain.toEnlargementChain
  simp only [hFree,empty_sdiff,card_empty,Nat.add_zero,Nat.zero_add] at hMarkGrowth
  change e.markCount ≤ 2 * e.steps at hMarkGrowth
  have hKeepL := e.retains_contacts L ((hLsub.trans sdiff_subset))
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
  rw [if_neg hx8] at hBudget
  have hMarks : e.marks.card = 3 := hm
  have hMarkCap : e.markCount ≤ 3 := by
    have hh := card_le_card (inter_subset_right : e.J ∩ e.marks ⊆ e.marks)
    change e.markCount ≤ e.marks.card at hh
    omega
  have hDef : e.deficit = 0 := by
    apply sum_eq_zero
    intro z hz
    have hzH := (mem_inter.mp hz).2
    by_cases hz8 : spokes G H z = 8
    · simp [hz8]
    · have hz7 := (hRows z hzH hz8).2
      simp [hz7]
  have hGradeDisc (z : Fin 67) (hzH : z ∈ H) :
      bareDegree G z + (if spokes G H z = 8 then 1 else 0) ≤ 9 + (7 - spokes G H z) := by
    by_cases hz8 : spokes G H z = 8
    · simp [hz8,marked_grade h z hzH hz8]
    · obtain ⟨hz9,hz7⟩ := hRows z hzH hz8
      simp [hz8,hz9,hz7]
  have hRaw := (e.discounted_raw ctx hGradeDisc).1
  have hRoot := e.raw_root_floor ctx hxH hxJ
  have hFloor := e.floor_cases (by omega) hAlpha
  rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega

#print axioms three_marks_all_nine_seven_unmarked_pure
end Erdos151.Order67.AfterIsolation
