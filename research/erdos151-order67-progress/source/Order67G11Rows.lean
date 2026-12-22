import Order67G11Physical
import Order67G11CoreFacts
import Order67G11ColourSound

/-! A checked row is either a weighted lower bound or a genuine order
exclusion. Both alternatives transfer to arbitrarily labelled children. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph Generalisation12.Luna RootedColoring
open scoped Classical

theorem checked_row_sound {H D s n j : Nat} {p : Table} {a : Dual} {goal : Option Nat}
    (prev : p.Sound H D (s-1)) (hu : p.j ≤ 100) (hj : j ≤ 50) (hs : s ≤ 13)
    (ok : checkRow p a H D s n j goal = true) (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ s)
    (hH : Erdos151.Order67.highCount G ≤ H) (hD : ∀ v, bareDegree G v ≤ D) :
    ∃ r : Nat, goal = some r ∧ (r : Int) ≤ scaledPotential 100 j (labelOriginal G) := by
  simp only [checkRow,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  by_cases good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c
  · exact checkColour_sound G h4 cap hH hD hs hj ok.1 good
  obtain ⟨core,v,hv⟩ := G11Core.noncolourable_population G h4 good
  have hd : G.degree v ≤ s := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  obtain ⟨pop,scan⟩ := ok.2.resolve_left (by omega)
  exact checkTotal_sound pop (physical_bound G hs hu prev scan h4 cap hH hD (Or.inr core))

/-- One induction step. The predecessor is a theorem on all labelled graphs,
so each application sees its own physical child without recomputing labels. -/
theorem checked_table_sound {H D s : Nat} {p T : Table} {duals : List Dual}
    (prev : p.Sound H D (s-1)) (ok : checkTable p T H D s duals = true) :
    T.Sound H D s := by
  obtain ⟨hu,hj,hs,len⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1
  apply table_of_rows hj len
  intro i hi
  obtain ⟨a,ha⟩ := row_of_check ok i hi
  exact checked_row_sound prev hu hj hs ha

#print axioms checked_row_sound
#print axioms checked_table_sound
end Erdos151.Order67.G11
