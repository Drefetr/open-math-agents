import Order67G11PrivateActual
import Order67G11PrivatePath
import Order67G11RepairReverse
import Order67G11Heavy

/-! A root at the basic floor forces at least six units of reverse
excess. The all-private alternative would assign forty distinct
repair pairs, which the path estimate excludes. -/
namespace Erdos151.Order67.G11.Repair
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

theorem reverse_six (G : SimpleGraph (Fin 67)) (L : ∀ y, SharedRoot G y 13)
    (h4 : G.CliqueFree 4) (cap : ∀ T, Safe G T → T.card ≤ 13)
    (v : Fin 67) (d : G.degree v = 13) (raw : rawSupply G L v ≤ 186) :
    6 ≤ ∑ x ∈ coverOutsiders G v, reverseCharge G v x := by
  have loose : rawSupply G L v ≤ 186 + 2*excess G v := by omega
  have eq := (paid G h4 cap v d ((charged G L v).trans loose)).1
  have seen : _ ≤ rawSupply G L v := charged G L v
  rcases split_repairs G L h4 cap v d loose with all|money
  · obtain ⟨p,X,ends,H⟩ := PrivatePath.actual G L h4 cap v d loose all
    exact (PrivatePath.impossible_assignment H (by omega)).elim
  exact money

#print axioms reverse_six
end Erdos151.Order67.G11.Repair
