import Order67FourFiveWidthVectors
import Order67FourFiveWidth22D6Block0
import Order67FourFiveWidth22D6Block16
import Order67FourFiveWidth22D6Block32

/-! At 83 edges, any degree-six root sees either six low vertices or one degree-seven vertex of link degree three. -/
namespace Erdos151.Order67

private def neighborDegree (rows : Array Nat) (w : Fin 6 → Nat) (i : Fin 6) : Nat :=
  1 + residualRootNeighborDegree 6 rows i.val + w i

private def edge83DegreeSixPattern (rows : Array Nat) (w : Fin 6 → Nat) : Prop :=
  (∀ i, neighborDegree rows w i = 6) ∨ ∃ j : Fin 6,
    residualRootNeighborDegree 6 rows j.val = 3 ∧
    ∀ i, neighborDegree rows w i = if i = j then 7 else 6

private instance (rows : Array Nat) (w : Fin 6 → Nat) : Decidable (edge83DegreeSixPattern rows w) := by
  unfold edge83DegreeSixPattern
  infer_instance

private abbrev edge83DegreeSixObstructions :=
  widthObstructions22_6_0 ++ widthObstructions22_6_16 ++ widthObstructions22_6_32

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem twenty_two_edge83_width_check : ∀ i : Fin 38,
    let rows := atlasLevel6Rows[i.val]?.getD #[]
    let budget := fourFiveRootWidthBudget 6 50 83 rows
    (fourFiveWidthObstructionCheck 15 6 budget rows
      (edge83DegreeSixObstructions[i.val]?.getD (.independent ∅)) ||
      (fourFiveWidthVectors 15 6 budget rows).all (fun w => decide (edge83DegreeSixPattern rows w))) = true := by
  decide +kernel

theorem twenty_two_edge83_degree_six_pattern (i : Fin 38) (w : Fin 6 → Nat)
    (hModel : let rows := atlasLevel6Rows[i.val]?.getD #[]
      FourFiveRootWidthModel 15 6 (fourFiveRootWidthBudget 6 50 83 rows) rows w) :
    let rows := atlasLevel6Rows[i.val]?.getD #[]
    let degree (j : Fin 6) := 1 + residualRootNeighborDegree 6 rows j.val + w j
    (∀ j, degree j = 6) ∨ ∃ j : Fin 6,
      residualRootNeighborDegree 6 rows j.val = 3 ∧ ∀ k, degree k = if k = j then 7 else 6 := by
  have h := twenty_two_edge83_width_check i
  rcases Bool.or_eq_true_iff.mp h with hObstruction | hVectors
  · exact (four_five_width_obstruction_excludes hModel _ hObstruction).elim
  · exact of_decide_eq_true (List.all_eq_true.mp hVectors w (four_five_width_vectors_complete hModel))

end Erdos151.Order67
