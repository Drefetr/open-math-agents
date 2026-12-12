import Order67ThirteenHighTwelveAfterIsolationEqualityTotal
import Order67ThirteenHighTwelveAfterIsolationRawEleven
import Order67ThirteenHighTwelveMarkedArithmetic

/-! Every high meets every isolated marked low row by ordinary adjacency. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_isolated_mark_rows_dominate_highs
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : (H.filter (fun y => spokes G H y = 8)).card ≤ 5)
    (hIso : ∀ y ∈ H, spokes G H y = 8 → bareContacts G H y = 0)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    {u v : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) :
    ∃ l ∈ (lows H).filter (Bare G u), G.Adj v l := by
  by_contra hn
  push_neg at hn
  let U := H.filter fun y => spokes G H y = 8
  let C := (lows H).filter (Bare G u)
  let I := insert v C
  have hC8 : C.card = 8 := hu8
  have hvC : v ∉ C := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hvH
  have hCind : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hI : G.IsIndepSet I := indep_insert_of_misses hCind hn
  have hI9 : I.card = 9 := by change (insert v C).card = 9; rw [card_insert_of_notMem hvC,hC8]
  have hIhigh : (I ∩ H).card = 1 := by
    have he : I ∩ H = {v} := by
      ext x
      simp only [I,mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨rfl | hx,hxH⟩
        · rfl
        · exact ((mem_sdiff.mp (mem_filter.mp hx).1).2 hxH).elim
      · intro hx
        subst x
        exact ⟨Or.inl rfl,hvH⟩
    rw [he,card_singleton]
  obtain ⟨e⟩ := exists_endpoint (G := G) (H := H) hI
  have hSize := e.size
  rw [hI9] at hSize
  have hMax := e.independent.card_le_indepNum
  have hSteps : e.steps ≤ 3 := by omega
  have hn9 : 9 ≤ e.J.card := by omega
  have hGrowth := e.high_growth
  rw [hIhigh] at hGrowth
  have hWidth : e.width + 17 ≤ 2 * e.J.card := by omega
  have hRet := e.retains_contacts C (show C ⊆ I from subset_insert _ _)
  rw [hC8] at hRet
  have hRetSub : C ∩ e.J ⊆ (e.J \ H).filter (Bare G u) := by
    intro x hx
    obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxLow,hux⟩ := mem_filter.mp hxC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxLow).2⟩,hux⟩
  have hRetCard := card_le_card hRetSub
  change (C ∩ e.J).card ≤ e.retainedLow u at hRetCard
  have hRetBound : 17 ≤ e.retainedLow u + e.J.card := by omega
  have hTotal : e.retainedLow u ≤ e.totalContacts u := by
    change ((e.J \ H).filter (Bare G u)).card ≤ (e.J.filter (Bare G u)).card
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  have huJ : u ∉ e.J := by
    intro huJ
    have hPos : 0 < e.retainedLow u := by omega
    obtain ⟨x,hx⟩ := card_pos.mp hPos
    have hux := (mem_filter.mp hx).2
    exact e.independent huJ (mem_sdiff.mp (mem_filter.mp hx).1).1 hux.1.ne hux.1
  have huU : u ∈ e.marks := mem_filter.mpr ⟨huH,hu8⟩
  have hOmit : 0 < (e.marks \ e.J).card := card_pos.mpr ⟨u,mem_sdiff.mpr ⟨huU,huJ⟩⟩
  have hMarks := card_sdiff_add_card_inter e.marks e.J
  rw [inter_comm] at hMarks
  change (e.marks \ e.J).card + e.markCount = e.marks.card at hMarks
  have hk : e.markCount + 1 ≤ e.marks.card := by omega
  have hmPos : 1 ≤ e.marks.card := by omega
  have hm5 : e.marks.card ≤ 5 := hm
  have hFloor := e.floor_cases hn9 hAlpha
  have hRoot := e.raw_root_floor ctx huH huJ
  have hRaw : e.floor + 15 ≤ e.raw + e.J.card := by omega
  have hBudget := e.isolated_budget ctx hH hIso huH huJ
  rw [if_pos hu8] at hBudget
  have hCross : e.floor + 2 * e.marks.card + 17 + e.deficit ≤
      6 * e.J.card + 28 + 3 * e.markCount := by omega
  have hUp := e.gen03_isolated_raw_bound ctx hIso hGrade
  have hGradeEleven := e.gen03_isolated_raw_eleven ctx hH hAlpha hP hmPos hIso
  have hEquality : e.raw + e.markCount = 5 * e.J.card + 4 * e.width + e.deficit →
      e.deficit + e.markCount ≤ e.width :=
    e.gen03_isolated_raw_equality_deficit ctx hH hAlpha hP hmPos hIso hGrade
  exact MarkedArithmetic.no_missed_row hm5 hk hFloor hWidth hCross hRaw hUp hGradeEleven hEquality

#print axioms gen03_isolated_mark_rows_dominate_highs
end Erdos151.Order67.LocalEndpoint
