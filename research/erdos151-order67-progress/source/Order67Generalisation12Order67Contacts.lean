import Order67Generalisation12ContactBounds
import Order67Generalisation12CompactCheck

namespace Erdos151.Order67.G12
open Finset SimpleGraph
open scoped BigOperators Classical

/-- Only the stage's order and safe cap enter the contact floor. The two
order-67 scans therefore share precisely the same graph-side floor. -/
theorem order67_contactFloor_eq (d b : Nat) :
    contactFloor fourteenStage d b = contactFloor fifteenStage d b := rfl

open Classical in
/-- The two signed contact score bounds for either order-67 scan. The remaining
proof inputs are the existing per-root floor, degree cap, and the chosen
triangle-free extensions of the marked links. -/
theorem order67_contact_score_bounds (G : SimpleGraph (Fin 67))
    (hd : ∀ y, G.degree y ≤ 13)
    (F : (y : Fin 67) → SimpleGraph {v // v ∈ markedNbrs G y})
    (hT : ∀ y, (F y).CliqueFree 3)
    (hExt : ∀ y a b, G.Adj a.val b.val → (F y).Adj a b)
    (hFloor : ∀ v,
      contactFloor fourteenStage (G.degree v) (bareDegree G v) ≤
        ∑ x ∈ coverOutsiders G v, contactLambda2 G v x)
    (S : Stage) (hS : S = fourteenStage ∨ S = fifteenStage) :
    let L := fun v => contactFloor S (G.degree v) (bareDegree G v)
    (-(4 * (contactPairBudget G : Int)) ≤
      (contactAllBudget2 G F : Int) - (∑ v, L v) - contactW2 G) ∧
    (-(4 * (contactPairBudget G : Int)) ≤
      (contactHighBudget2 G 13 : Int) - (∑ v ∈ highSet G, L v) - contactW2 G) := by
  rcases hS with rfl | rfl
  · exact doubled_contact_score_bounds G 13 hd F hT hExt _ hFloor
  · simp_rw [← order67_contactFloor_eq]
    exact doubled_contact_score_bounds G 13 hd F hT hExt _ hFloor

#print axioms order67_contactFloor_eq
#print axioms order67_contact_score_bounds
end Erdos151.Order67.G12
