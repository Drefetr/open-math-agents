import Order67Generalisation14LowRamseyCore

/-! A bipartite neighbourhood can be restored regardless of the colours of the remaining edges. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph RootedColoring
open scoped Classical

theorem restore_bipartite {n : Nat} (G : SimpleGraph (Fin n)) (v : Fin n)
    (f : Fin n → Bool) (proper : ∀ a∈G.neighborFinset v, ∀ b∈G.neighborFinset v, G.Adj a b → f a≠f b)
    (color : Fin n → Fin n → Bool) (hcolor : GoodEdgeColoring (G.deleteIncidenceSet v) color) :
    ∃ co, GoodEdgeColoring G co := by
  classical
  let restored (a b : Fin n) : Bool := if a=v then f b else if b=v then f a else color a b
  have keep (a b : Fin n) (ha : a≠v) (hb : b≠v) : restored a b=color a b := by
    simp [restored,ha,hb]
  have rootTriangle (a b : Fin n) (hva : G.Adj v a) (hab : G.Adj a b) (hvb : G.Adj v b) :
      ¬ (restored v a = restored a b ∧ restored a b = restored b v) := by
    rintro ⟨e,d⟩
    apply proper a ((G.mem_neighborFinset _ _).mpr hva) b ((G.mem_neighborFinset _ _).mpr hvb) hab
    simpa [restored,hvb.ne.symm] using e.trans d
  refine ⟨restored,?_,?_⟩
  · intro a b
    by_cases ha : a=v <;> by_cases hb : b=v <;> simp [restored,ha,hb,hcolor.1 a b]
  · rintro a b c hab hbc hca ⟨hfirst, hsecond⟩
    by_cases ha : a = v
    · subst a
      exact rootTriangle b c hab hbc hca.symm ⟨hfirst, hsecond⟩
    by_cases hb : b = v
    · subst b
      exact rootTriangle c a hbc hca hab.symm ⟨hsecond, (hfirst.trans hsecond).symm⟩
    by_cases hc : c = v
    · subst c
      exact rootTriangle a b hca hab hbc.symm ⟨(hfirst.trans hsecond).symm, hfirst⟩
    apply hcolor.2 a b c
      (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hab, ha, hb⟩)
      (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hbc, hb, hc⟩)
      (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hca, hc, ha⟩)
    exact ⟨by simpa only [keep a b ha hb, keep b c hb hc] using hfirst,
      by simpa only [keep b c hb hc, keep c a hc ha] using hsecond⟩


#print axioms restore_bipartite
end Erdos151.Order67.G14
