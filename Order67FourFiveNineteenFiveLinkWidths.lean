import Order67FourFiveWidthVectors
import Order67FourFiveWidth19D5Block0

/-! Checked degree labels and local links for a degree-five root at 56 edges. -/
namespace Erdos151.Order67

open Finset SimpleGraph

def nineteenCycleLabels (rows : Array Nat) (degree : Fin 5 → Nat) (y : Fin 5) :
    Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
  let vertices := List.finRange 5
  let z := (vertices.find? fun k => k != y && degree k == 5).getD 0
  let a := (vertices.find? fun k => degree k == 6 && residualRootAdj rows y.val k.val).getD 0
  let b := (vertices.find? fun k => degree k == 6 && residualRootAdj rows z.val k.val).getD 0
  let p := (vertices.find? fun k => degree k == 6 && k != a && k != b).getD 0
  (z, a, b, p)

def NineteenFiveLinkWidthProfile (rows : Array Nat) (degree : Fin 5 → Nat) : Prop :=
  let link := atlasGraphOfRows (n := 5) rows
  let six := ((univ : Finset (Fin 5)).filter fun k => degree k = 6).card
  (∀ k, degree k ≤ 6) ∧ six ≤ 3 ∧
    (six = 2 → ∀ x y, link.Adj x y →
      (∀ u, u ≠ x → link.Adj x u) ∨ (∀ u, u ≠ y → link.Adj y u)) ∧
    (six = 3 → ∀ y : Fin 5, degree y = 5 →
      let labels := nineteenCycleLabels rows degree y
      let z := labels.1
      let a := labels.2.1
      let b := labels.2.2.1
      let p := labels.2.2.2
      degree z = 5 ∧ link.Adj y z ∧ (∀ u, degree u = 5 → u = y ∨ u = z) ∧
      degree a = 6 ∧ degree b = 6 ∧ degree p = 6 ∧ a ≠ b ∧ ¬ link.Adj a b ∧
      link.Adj a p ∧ link.Adj b p ∧
      (∀ u, degree u = 6 → (link.Adj y u ↔ u = a)) ∧
      (∀ u, degree u = 6 → (link.Adj z u ↔ u = b)))

set_option synthInstance.maxSize 1024 in
private instance (rows : Array Nat) (degree : Fin 5 → Nat) : Decidable (NineteenFiveLinkWidthProfile rows degree) := by
  dsimp only [NineteenFiveLinkWidthProfile]
  infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem nineteen_five_link_width_check : ∀ i : Fin 14,
    let rows := atlasLevel5Rows[i.val]?.getD #[]
    let budget := fourFiveRootWidthBudget 5 33 56 rows
    (fourFiveWidthObstructionCheck 13 5 budget rows (widthObstructions19_5_0[i.val]?.getD (.independent ∅)) ||
      (fourFiveWidthVectors 13 5 budget rows).all (fun w => decide (NineteenFiveLinkWidthProfile rows
        (fun k => 1 + residualRootNeighborDegree 5 rows k.val + w k)))) = true := by
  decide +kernel

theorem nineteen_five_link_width_profile (i : Fin 14) (w : Fin 5 → Nat)
    (hModel : let rows := atlasLevel5Rows[i.val]?.getD #[]
      FourFiveRootWidthModel 13 5 (fourFiveRootWidthBudget 5 33 56 rows) rows w) :
    let rows := atlasLevel5Rows[i.val]?.getD #[]
    NineteenFiveLinkWidthProfile rows (fun k => 1 + residualRootNeighborDegree 5 rows k.val + w k) := by
  rcases Bool.or_eq_true_iff.mp (nineteen_five_link_width_check i) with hObstruction | hVectors
  · exact (four_five_width_obstruction_excludes hModel _ hObstruction).elim
  · exact of_decide_eq_true (List.all_eq_true.mp hVectors w (four_five_width_vectors_complete hModel))

end Erdos151.Order67
