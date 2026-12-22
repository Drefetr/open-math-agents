import Order67G11ThreeFloor
import Order67G11DoubleSaving
import Order67G11Heavy

/-! Price all contacts before clipping. This gives the gain at a
degree-thirteen vertex even if its high outsiders consume all their
allowances. The basic local bound suffices at other vertices. -/
namespace Erdos151.Order67.G11.Double
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
include h4 cap

theorem supply (v : Fin 67) (d : G.degree v = 13) (hb : 9 ≤ bareDegree G v) :
    190 ≤ rawSupply G X v :=
  (Three.contact_floor G v h4 cap d hb).trans (unclipped_price_bound G X v)

theorem increase_le (v : Fin 67) :
    strongContactFloorAt 67 13 (G.degree v) (bareDegree G v) +
      increase (G.degree v) (bareDegree G v) ≤ rawSupply G X v := by
  unfold increase
  split
  · next g =>
    have h := supply G X h4 cap v g.1 (by omega)
    rw [g.1]
    have bd : bareDegree G v ≤ 13 := by have := original_partition G v; omega
    have bound : ∀ b : Fin 14, strongContactFloorAt 67 13 13 b.val + 4 ≤ 190 := by decide
    exact (bound ⟨bareDegree G v, Nat.lt_succ_of_le bd⟩).trans h
  rw [Nat.add_zero]
  exact (strongContactFloorAt_le_lambdaSum G v h4 cap le_rfl).trans (low_price_bound G X v)

#print axioms supply
#print axioms increase_le
end Erdos151.Order67.G11.Double
