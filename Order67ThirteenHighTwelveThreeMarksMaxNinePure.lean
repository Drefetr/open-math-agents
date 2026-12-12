import Order67ThirteenHighTwelveMarkReduction
import Order67ThirteenHighTwelveThreeMarksNineSevenRow

/-! Three marks and maximum grade nine force purity at each (9,7) high, even in mixed profiles. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint exists_endpoint)
open TwelveHighUpper (bare_row_independent bare_row_card omitted_of_positive_low_contacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

theorem three_marks_max_nine_nine_seven_pure
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9) (hxH : x ∈ H)
    (hx9 : bareDegree G x = 9) (hx7 : spokes G H x = 7) : PureAt G x := by
  have hx8 : spokes G H x ≠ 8 := by omega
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
  have hTop (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 10 := (hCap z hz).trans (by decide)
  have hGrade (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 9 + (7-spokes G H z) :=
    (hCap z hz).trans (Nat.le_add_right _ _)
  have hNo : ((e.J ∩ H).filter (fun z => bareDegree G z = 10)).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz',he⟩ := mem_filter.mp hz
    have hh := hCap z (mem_inter.mp hz').2
    omega
  have hRaw := (e.raw_with_grade_ten_count ctx (marked_grade h) hTop hGrade).1
  rw [hNo] at hRaw
  have hRoot := e.raw_root_floor ctx hxH hxJ
  have hFloor := e.floor_cases (by omega) hAlpha
  rcases hFloor with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega

theorem original_three_marks_max_nine_nine_seven_pure {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    (H.filter (fun z => spokes G H z = 8)).card = 3 → (∀ z ∈ H, bareDegree G z ≤ 9) →
    ∀ x ∈ H, bareDegree G x = 9 → spokes G H x = 7 → PureAt G x := by
  intro H hm hCap x hx h9 h7
  have hH : H.card = 13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have hPos : 1 ≤ (H.filter (fun z => spokes G H z = 8)).card := by omega
  exact three_marks_max_nine_nine_seven_pure ctx hH ha
    (AfterIsolation.original_graph_after_isolation hG hc hn ha hPos) hm hCap hx h9 h7

#print axioms original_three_marks_max_nine_nine_seven_pure
#print axioms three_marks_max_nine_nine_seven_pure
end Erdos151.Order67.AfterIsolation
