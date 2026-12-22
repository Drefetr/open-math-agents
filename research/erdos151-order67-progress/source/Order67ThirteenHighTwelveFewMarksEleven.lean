import Order67ThirteenHighTwelveFourMarksGrade

/-! Mark-free elevens and twelves constrain high neighbourhoods when few marks remain. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {x : Fin 67}

theorem mark_free_neighbour_spoke_bound
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8)
    (hI : G.IsIndepSet I) (hAdj : ∀ z ∈ I, G.Adj x z) (hRow : bareRow G x ⊆ I)
    (hn : 11 ≤ I.card) :
    let m := (H.filter (fun z => spokes G H z = 8)).card
    (I.card = 11 → 2 * m + spokes G H x ≤ 9) ∧
    (I.card = 12 → 2 * m + spokes G H x ≤ 2) := by
  intro m
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) hI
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
  have hLkeep := e.retains_contacts L (hLsub.trans sdiff_subset)
  have hLend : (L ∩ e.J).card ≤ e.retainedLow x := card_le_card (fun z hz => by
    obtain ⟨hzL,hzJ⟩ := mem_inter.mp hz
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzJ,(mem_sdiff.mp hzL).2⟩,(mem_filter.mp (mem_sdiff.mp hzL).1).2⟩)

  have hs := e.size
  have hMax := e.independent.card_le_indepNum.trans_eq hAlpha
  have hf := e.floor_cases (by omega) hAlpha
  have ha := e.isolated_budget_all ctx hH hIso
  change e.floor + 2*m + _ + _ ≤ _ at ha
  by_cases hxJ : x ∈ e.J
  · have hz : e.retainedLow x = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr (fun y hy => by
        obtain ⟨hyL,hxy⟩ := mem_filter.mp hy
        exact e.independent hxJ (mem_sdiff.mp hyL).1 hxy.1.ne hxy.1)
    constructor <;> intro hn' <;> rcases hf with hp | hp | hp | hp <;> omega
  · have hb := e.isolated_budget ctx hH hIso hxH hxJ
    rw [if_neg hx8] at hb
    change e.floor + 2*m + _ + _ + _ ≤ _ at hb
    constructor <;> intro hn' <;> rcases hf with hp | hp | hp | hp <;> omega

theorem grade_eleven_spokes_and_purity
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hxH : x ∈ H) (hb : bareDegree G x = 11) :
    let m := (H.filter (fun z => spokes G H z = 8)).card
    2 * m + spokes G H x ≤ 9 ∧
    (2 < 2 * m + spokes G H x → ∀ y, G.Adj x y → Bare G x y) := by
  intro m
  have hx8 : spokes G H x ≠ 8 := fun h8 => by have := marked_grade h x hxH h8; omega
  let A := bareRow G x
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent x
  have hSize : A.card = 11 := (TwelveHighUpper.bare_row_card x).trans hb
  have hAdj (y : Fin 67) (hy : y ∈ A) : G.Adj x y := (mem_filter.mp hy).2.1
  refine ⟨(mark_free_neighbour_spoke_bound ctx hH hAlpha h hxH hx8 hA hAdj Subset.rfl hSize.ge).1 hSize, ?_⟩
  intro hgt y hxy
  by_contra hn
  have hyA : y ∉ A := fun hy => hn (mem_filter.mp hy).2
  have hI : G.IsIndepSet (insert y A : Finset (Fin 67)) := indep_insert_of_misses hA (fun z hz hyz =>
    (mem_filter.mp hz).2.2 ⟨y,hxy.symm,hyz⟩)
  have h12 : (insert y A).card = 12 := by rw [card_insert_of_notMem hyA,hSize]
  have hi := (mark_free_neighbour_spoke_bound ctx hH hAlpha h hxH hx8 hI (fun z hz => by
    rcases mem_insert.mp hz with rfl | hz
    · exact hxy
    · exact hAdj z hz) (subset_insert _ _) (by omega)).2 h12
  exact (Nat.not_lt_of_ge hi) hgt

theorem grade_ten_pure_of_mark_spoke_sum
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hxH : x ∈ H) (hb : bareDegree G x = 10)
    (hgt : 9 < 2 * (H.filter (fun z => spokes G H z = 8)).card + spokes G H x) :
    ∀ y, G.Adj x y → Bare G x y := by
  have hx8 : spokes G H x ≠ 8 := fun h8 => by have := marked_grade h x hxH h8; omega
  intro y hxy
  by_contra hn
  let A := bareRow G x
  have hyA : y ∉ A := fun hy => hn (mem_filter.mp hy).2
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent x
  have hI : G.IsIndepSet (insert y A : Finset (Fin 67)) := indep_insert_of_misses hA (fun z hz hyz =>
    (mem_filter.mp hz).2.2 ⟨y,hxy.symm,hyz⟩)
  have hc : A.card = 10 := (TwelveHighUpper.bare_row_card x).trans hb
  have h11 : (insert y A).card = 11 := by rw [card_insert_of_notMem hyA,hc]
  have hi := (mark_free_neighbour_spoke_bound ctx hH hAlpha h hxH hx8 hI (fun z hz => by
    rcases mem_insert.mp hz with rfl | hz
    · exact hxy
    · exact (mem_filter.mp hz).2.1) (subset_insert _ _) h11.ge).1 h11
  exact (Nat.not_lt_of_ge hi) hgt

#print axioms mark_free_neighbour_spoke_bound
#print axioms grade_eleven_spokes_and_purity
#print axioms grade_ten_pure_of_mark_spoke_sum
end Erdos151.Order67.AfterIsolation
