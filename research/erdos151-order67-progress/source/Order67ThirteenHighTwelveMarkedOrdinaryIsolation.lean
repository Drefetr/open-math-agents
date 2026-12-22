import Order67ThirteenHighTwelveMarkedRowsDominate
import Order67ThirteenHighTwelveMarkedIsolation

/-! The original graph has ordinary isolated marks and dominating marked low rows. -/
namespace Erdos151.Order67.LocalEndpoint
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem gen03_marks_ordinary_isolated_and_rows_dominate
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : (H.filter (fun y => spokes G H y = 8)).card ≤ 5)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y)) :
    (∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) ∧
    (∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H,
      ∃ l ∈ (lows H).filter (Bare G u), G.Adj v l) := by
  have hIso := gen03_marks_bare_isolated ctx hH hAlpha hP hm hGrade
  have hRows : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H,
      ∃ l ∈ (lows H).filter (Bare G u), G.Adj v l := by
    intro u hu hu8 v hv
    exact gen03_isolated_mark_rows_dominate_highs ctx hH hAlpha hP hm hIso hGrade hu hu8 hv
  refine ⟨?_,hRows⟩
  intro u hu hu8 v hv huv
  obtain ⟨l,hl,hvl⟩ := hRows u hu hu8 v hv
  exact (mem_filter.mp hl).2.2 ⟨v,huv.symm,hvl⟩

#print axioms gen03_marks_ordinary_isolated_and_rows_dominate
end Erdos151.Order67.LocalEndpoint
