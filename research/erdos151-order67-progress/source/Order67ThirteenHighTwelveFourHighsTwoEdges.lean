import Order67ThirteenHighTwelveLocalEndpoint

/-! Two actual disjoint matching edges bound independent sets in a four-cycle. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical

theorem four_highs_two_edges_independence_at_most_two
    {G : SimpleGraph (Fin 67)} {C : Finset (Fin 67)} {a b c d : Fin 67}
    (hC : C = ({a,b} : Finset (Fin 67)) ∪ {c,d})
    (hab : G.Adj a b) (hcd : G.Adj c d) :
    ∀ T : Finset (Fin 67), T ⊆ C → G.IsIndepSet T → T.card ≤ 2 := by
  intro T hTC hInd
  have hOne (p q : Fin 67) (hpq : G.Adj p q) : (T ∩ {p,q}).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    by_contra hne
    have hxT := (mem_inter.mp hx).1
    have hyT := (mem_inter.mp hy).1
    have hxPair : x = p ∨ x = q := by simpa using (mem_inter.mp hx).2
    have hyPair : y = p ∨ y = q := by simpa using (mem_inter.mp hy).2
    rcases hxPair with rfl | rfl <;> rcases hyPair with rfl | rfl
    · exact hne rfl
    · exact (hInd hxT hyT hpq.ne) hpq
    · exact (hInd hxT hyT hpq.symm.ne) hpq.symm
    · exact hne rfl
  have hSub : T ⊆ (T ∩ {a,b}) ∪ (T ∩ {c,d}) := by
    intro z hz
    have hzC := hTC hz
    rw [hC] at hzC
    rcases mem_union.mp hzC with h | h
    · exact mem_union_left _ (mem_inter.mpr ⟨hz,h⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hz,h⟩)
  have hBound := (card_le_card hSub).trans (card_union_le _ _)
  have hP := hOne a b hab
  have hQ := hOne c d hcd
  omega

theorem four_highs_two_bare_edges_independence_at_most_two
    {G : SimpleGraph (Fin 67)} {C : Finset (Fin 67)} {a b c d : Fin 67}
    (hC : C = ({a,b} : Finset (Fin 67)) ∪ {c,d})
    (hab : Bare G a b) (hcd : Bare G c d) :
    ∀ T : Finset (Fin 67), T ⊆ C → G.IsIndepSet T → T.card ≤ 2 :=
  four_highs_two_edges_independence_at_most_two hC hab.1 hcd.1

#print axioms four_highs_two_edges_independence_at_most_two
#print axioms four_highs_two_bare_edges_independence_at_most_two
end Erdos151.Order67.AfterIsolation
