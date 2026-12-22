import Order67ThirteenHighTwelveNearMarkedLowPrivateFiber
import Order67ThirteenHighTwelveNearMarkedLowDomination
import Order67AtMostFiveHighCommon

/-! Marked near-eight rows are low-local with private fibers of size at most two. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open AtMostFiveHigh (fiber fiber_private fiber_card_le_two)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H C : Finset (Fin 67)} {u : Fin 67}

theorem near_marked_low_eight_low_local_fiber_capacity
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h : Conclusion G H) (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hC : G.IsIndepSet C) (hC8 : C.card = 8) (hLow : ∀ l ∈ C, l ∉ H)
    (hSeven : 7 ≤ bareContacts G C u) :
    (∀ x ∈ lows H \ C, ∃ a ∈ C, G.Adj x a) ∧
    ∀ a ∈ C, (fiber G C (lows H \ C) a).card ≤ 2 := by
  refine ⟨near_marked_low_eight_dominates_lows ctx hH hAlpha h huH hu8 hC hC8 hLow hSeven,?_⟩
  intro a ha
  have hClique : G.IsClique (fiber G C (lows H \ C) a : Set (Fin 67)) := by
    intro x hx y hy hxy
    have hxO := (mem_filter.mp hx).1
    have hyO := (mem_filter.mp hy).1
    exact near_marked_low_private_pair_adjacent ctx hH hAlpha h hGrade huH hu8 hC hC8 hLow hSeven ha
      (fiber_private hx (mem_sdiff.mp hxO).2) (fiber_private hy (mem_sdiff.mp hyO).2)
      (mem_sdiff.mp (mem_sdiff.mp hxO).1).2 (mem_sdiff.mp (mem_sdiff.mp hyO).1).2 hxy
  exact fiber_card_le_two ctx.fourFree hClique

#print axioms near_marked_low_eight_low_local_fiber_capacity
end Erdos151.Order67.AfterIsolation
