import Order67ThirteenHighTwelveFewMarksNineSevenAnchors
import Order67ThirteenHighTwelveGradeNinePopulation

/-! The original grade-nine face with at most two marks has actual (9,7) highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_original_few_marks_nine_seven {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ S, Safe G S → S.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    let M := H.filter (fun z => spokes G H z = 8)
    let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
    (∀ z ∈ H, bareDegree G z ≤ 9) → M.card ≤ 2 → 1 ≤ A.card ∧ (M.card = 1 → 2 ≤ A.card) := by
  intro H M A hCap hFew
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hg
    exact hv (mem_filter.mpr ⟨mem_univ _,hg⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hPos : 1 ≤ M.card := (rank_twelve_original_grade_nine_population hG hc hn ha hCap).1
  have h := AfterIsolation.original_graph_after_isolation hG hc hn ha hPos
  obtain ⟨x,hx⟩ := card_pos.mp hPos
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) x)
  obtain ⟨_,_,_,hOne,hTwo⟩ := AfterIsolation.few_marks_grade_nine_row_has_nine_seven ctx hH ha
    (fun _ hv => (by decide : 5 ≤ 6).trans (mem_filter.mp hv).2) h hCap (mem_filter.mp hx).1 (mem_filter.mp hx).2 e hFew
  have hLe : ((e.J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card ≤ A.card :=
    card_le_card (filter_subset_filter _ inter_subset_right)
  exact ⟨hOne.trans hLe,fun hm => (hTwo hm).trans hLe⟩

#print axioms rank_twelve_original_few_marks_nine_seven
end Erdos151.Order67
