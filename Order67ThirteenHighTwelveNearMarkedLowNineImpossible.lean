import Order67ThirteenHighTwelveAfterIsolation
import Order67ThirteenHighTwelveAfterIsolationRawBound

/-! No independent low nine retains six spokes of an isolated mark. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open LocalEndpoint (Endpoint exists_endpoint)
open TwelveHighUpper (omitted_of_positive_low_contacts)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H C : Finset (Fin 67)} {u : Fin 67}

theorem near_marked_low_nine_six_spokes_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9 + (7 - spokes G H x))
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hC : G.IsIndepSet C) (hC9 : C.card = 9) (hLow : ∀ l ∈ C, l ∉ H)
    (hSix : 6 ≤ bareContacts G C u) : False := by
  obtain ⟨e⟩ := exists_endpoint (H := H) hC
  have hCH : C ∩ H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hLow x (mem_inter.mp hx).1 (mem_inter.mp hx).2
  have hSize := e.size
  have hGrow := e.high_growth
  rw [hCH,card_empty] at hGrow
  let B := C.filter (Bare G u)
  have hKeep := e.retains_contacts B (filter_subset _ _)
  have hRetLe : (B ∩ e.J).card ≤ e.retainedLow u := by
    apply card_le_card
    intro l hl
    obtain ⟨hlB,hlJ⟩ := mem_inter.mp hl
    obtain ⟨hlC,hul⟩ := mem_filter.mp hlB
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hlJ,hLow l hlC⟩,hul⟩
  change 6 ≤ B.card at hSix
  have hRet : 15 ≤ e.J.card + e.retainedLow u := by omega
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
  have hRaw := e.gen03_isolated_raw_bound ctx hIso hGrade
  have huM : u ∈ e.marks := mem_filter.mpr ⟨huH,hu8⟩
  have hSub : e.J ∩ e.marks ⊆ e.marks.erase u := fun x hx =>
    mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
  have hK := card_le_card hSub
  rw [card_erase_of_mem huM] at hK
  change e.markCount ≤ e.marks.card - 1 at hK
  have hm : 1 ≤ e.marks.card := card_pos.mpr ⟨u,huM⟩
  have hMaxHigh : ∀ x ∈ e.J ∩ H, bareDegree G x ≤ 12 := by
    intro x hx
    exact (bare_degree_le_independence_number G x).trans_eq hAlpha
  have hCoarse := independent_bare_sum_high_low_cap ctx.lowGrade (I := e.J) (r := 12) hMaxHigh
  change e.raw ≤ 5 * (e.J \ H).card + 12 * e.width at hCoarse
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hCases := e.floor_cases hN hAlpha
  rcases hCases with ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ | ⟨hn,hf⟩ <;> omega

#print axioms near_marked_low_nine_six_spokes_impossible
end Erdos151.Order67.AfterIsolation
