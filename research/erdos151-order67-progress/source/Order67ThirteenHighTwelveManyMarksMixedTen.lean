import Order67ThirteenHighTwelveFourMarkNineSeven

/-! A ten made of ordinary neighbours of a high is too narrow when it retains many low spokes. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {x : Fin 67}

theorem many_marks_mixed_neighbour_ten_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8)
    (hCase : (4 ≤ (H.filter (fun z => spokes G H z = 8)).card ∧ 7 ≤ spokes G H x ∧ 8 ≤ bareDegree G x) ∨
      (5 ≤ (H.filter (fun z => spokes G H z = 8)).card ∧ 6 ≤ spokes G H x ∧ 9 ≤ bareDegree G x))
    (hI : G.IsIndepSet I) (hTen : I.card = 10) (hAdj : ∀ z ∈ I, G.Adj x z) (hRow : bareRow G x ⊆ I) : False := by
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) hI
  change (4 ≤ e.marks.card ∧ _ ∧ _) ∨ (5 ≤ e.marks.card ∧ _ ∧ _) at hCase
  have hm : 4 ≤ e.marks.card := by rcases hCase with h | h <;> omega
  have hTop (z : Fin 67) (hz : z ∈ H) := (four_marks_grade_ten_pure ctx hH hAlpha h hm hz).1
  have hIso (z : Fin 67) (hz : z ∈ H) (h8 : spokes G H z = 8) : bareContacts G H z = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun y hy =>
      (h.1 z hz h8).1 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1))
  have hFree : I ∩ e.marks = ∅ := eq_empty_iff_forall_notMem.mpr (fun z hz => by
    obtain ⟨hzI,hzM⟩ := mem_inter.mp hz
    exact (h.1 z (mem_filter.mp hzM).1 (mem_filter.mp hzM).2).1 x hxH (hAdj z hzI).symm)
  have hMarkGrowth := enlargement_chain_high_count (H := e.marks) e.chain.toEnlargementChain
  simp only [hFree,empty_sdiff,card_empty,Nat.add_zero,Nat.zero_add] at hMarkGrowth
  change e.markCount ≤ 2 * e.steps at hMarkGrowth
  let L := bareRow G x \ H
  have hLSize : L.card = spokes G H x := by
    have hp := card_sdiff_add_card_inter (bareRow G x) H
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
    rw [TwelveHighUpper.bare_row_card] at hp
    change ((bareRow G x) \ H).card = _
    omega
  have hLsub : L ⊆ I \ H := fun z hz => mem_sdiff.mpr ⟨hRow (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
  have hLinc := card_le_card hLsub
  have hIpart := card_sdiff_add_card_inter I H
  have hGrow := e.high_growth
  have hLkeep := e.retains_contacts L (hLsub.trans sdiff_subset)
  have hLend : (L ∩ e.J).card ≤ e.retainedLow x := card_le_card (fun z hz => by
    obtain ⟨hzL,hzJ⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzJ,(mem_sdiff.mp hzL).2⟩,(mem_filter.mp (mem_sdiff.mp hzL).1).2⟩)
  have hKeep := e.retains_contacts (bareRow G x) hRow
  rw [TwelveHighUpper.bare_row_card] at hKeep
  have hEnd : ((bareRow G x) ∩ e.J).card ≤ e.totalContacts x :=
    card_le_card (fun z hz => mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩)
  have hs := e.size
  have hf := e.floor_cases (by omega) hAlpha
  have hMax := e.independent.card_le_indepNum.trans_eq hAlpha
  have hxo := TwelveHighUpper.omitted_of_positive_low_contacts e.independent
    (show 0 < e.retainedLow x by rcases hCase with h | h <;> omega)
  have hb := e.isolated_budget ctx hH hIso hxH hxo
  rw [if_neg hx8] at hb
  have hRaw := (e.raw_with_grade_ten_count ctx (marked_grade h) hTop hGrade).1
  have hTwo := two_per_selected_ten h e
  have hRoot := e.raw_root_floor ctx hxH hxo
  rcases hCase with hc | hc <;> rcases hf with hf | hf | hf | hf <;> omega

theorem many_marks_nine_high_spokes_pure
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (hxH : x ∈ H) (hx9 : bareDegree G x = 9)
    (hCase : (4 ≤ (H.filter (fun z => spokes G H z = 8)).card ∧ 7 ≤ spokes G H x) ∨
      (5 ≤ (H.filter (fun z => spokes G H z = 8)).card ∧ 6 ≤ spokes G H x)) :
    ∀ v, G.Adj x v → Bare G x v := by
  intro v hxv
  by_contra hn
  let A := bareRow G x
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent x
  have hvA : v ∉ A := fun hv => hn (mem_filter.mp hv).2
  have hI : G.IsIndepSet (insert v A : Finset (Fin 67)) := indep_insert_of_misses hA (fun y hy hvy =>
    (mem_filter.mp hy).2.2 ⟨v,hxv.symm,hvy⟩)
  have hx8 : spokes G H x ≠ 8 := fun h8 => by have := marked_grade h x hxH h8; omega
  apply many_marks_mixed_neighbour_ten_impossible ctx hH hAlpha h hGrade hxH hx8 _ hI
  · rw [card_insert_of_notMem hvA,TwelveHighUpper.bare_row_card,hx9]
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact hxv
    · exact (mem_filter.mp hz).2.1
  · exact subset_insert _ _
  · rcases hCase with ⟨hm,hc⟩ | ⟨hm,hc⟩
    · exact Or.inl ⟨hm,hc,by omega⟩
    · exact Or.inr ⟨hm,hc,hx9.ge⟩

#print axioms many_marks_mixed_neighbour_ten_impossible
#print axioms many_marks_nine_high_spokes_pure
end Erdos151.Order67.AfterIsolation
