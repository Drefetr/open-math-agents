import Order67G11Bounds
import Order67G11TwentyTables
import Order67Generalisation12Inherited

/-! The historical order-55 coordinates for labelled children of the
degree-ten branch. This comparison is separate from the rank-free endpoint. -/
namespace Erdos151.Order67.G11
open Generalisation12.Luna
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]
  (L : LabelledGraph V) [DecidableRel L.graph.Adj] [DecidableRel L.forbidden.Adj]
  (cls : ChildClass L 12) (hHigh : Generalisation12.Luna.highCount L ≤ 12)
  (hOrder : Fintype.card V = 55)

include cls hHigh hOrder

/-- The inherited forbidden-edge budget and the weight-33 row force at least
78 marked edges. The weight-35 estimate averages the two certified rows. -/
theorem q55_weighted_bounds :
    22154 ≤ scaledPotential 100 30 L ∧ 21438 ≤ scaledPotential 100 35 L ∧
    22076 ≤ scaledPotential 100 31 L := by
  have hd : ∀ v, L.forbidden.degree v ≤ 13 :=
    fun v => (cls.2.2.2 v).trans (by decide)
  have h33 : 21920 ≤ scaledPotential 100 33 L := by
    have h := (Twenty.table12_sound L cls.1 cls.2.1 hHigh hd).2
    rw [hOrder] at h
    exact h
  have h37 : 20955 ≤ scaledPotential 100 37 L := by
    have h := (table12_sound L cls.1 cls.2.1 (hHigh.trans (by decide)) hd).2
    rw [hOrder] at h
    exact h
  have hB := q55_forbidden_edge_count_le167 L hOrder cls.2.2.2 hHigh
  have hpart := graph_edges_eq_forbidden_add_marked L
  unfold scaledPotential at h33 h37 ⊢
  push_cast at h33 h37 ⊢
  have hM : 78 ≤ (markedGraph L).edgeFinset.card := by omega
  exact ⟨by omega, by omega, by omega⟩

/-- Both former input coordinates hold for the same labelled child. -/
theorem q55_historical_coordinates :
    22001 ≤ scaledPotential 100 30 L ∧ 21410 ≤ scaledPotential 100 35 L := by
  obtain ⟨h30,h35,_⟩ := q55_weighted_bounds L cls hHigh hOrder
  exact ⟨le_trans (by decide) h30, le_trans (by decide) h35⟩

/-- Direct comparison with the historical order-55 weight-31 floor. -/
theorem q55_historical_floor : 21897 ≤ scaledPotential 100 31 L :=
  le_trans (by decide) (q55_weighted_bounds L cls hHigh hOrder).2.2

#print axioms q55_weighted_bounds
#print axioms q55_historical_coordinates
#print axioms q55_historical_floor
end Erdos151.Order67.G11
