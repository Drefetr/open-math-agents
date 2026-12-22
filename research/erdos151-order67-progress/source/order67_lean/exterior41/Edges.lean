import order67_lean.exterior41.Private

namespace Erdos151.Order67.Exterior41
open Reduction

/-- Each unordered edge is counted at its smaller endpoint. -/
noncomputable def edges (Q : Host) : Int := pairs fun i j => Q.adj i j ∧ i < j

theorem edge_total (Q : Host) :
    edges Q = total (fun x => total fun y => keep (Q.adj x y ∧ x < y) 1) := by
  simp only [indicator]
  unfold edges pairs total
  induction List.finRange 67 with
  | nil => rfl
  | cons v vs ih => simp [ih]

theorem twice_edges (Q : Host) : twice Q = 2 * edges Q := by
  let f := fun x y => keep (Q.adj x y ∧ x < y) 1
  rw [← sum_degree,edge_total,Int.two_mul]
  change _ = total (fun x => total (f x)) + total (fun x => total (f x))
  have split : total (fun x => total (f x)) + total (fun y => total (fun x => f x y)) =
      total (fun x => total (f x)) + total (fun x => total (f x)) := by rw [← transpose f]
  rw [← split,← total_add]
  apply total_congr
  intro x
  unfold degree
  rw [← indicator,← total_add]
  apply total_congr
  intro y
  by_cases e : Q.adj x y
  · have ne : x ≠ y := fun h => Q.loopless y (h ▸ e)
    by_cases lt : x < y
    · simp [f,keep,e,lt,show ¬ y < x from fun h => Nat.lt_irrefl _ (Nat.lt_trans lt h)]
    · simp [f,keep,e,Q.symm e,lt,show y < x from Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (fun h => ne (Fin.ext h.symm))]
  · have r : ¬ Q.adj y x := fun h => e (Q.symm h)
    simp [f,keep,e,r]

theorem at_most_123 {Q : Host} (caps : AllCaps Q) (small : order Q ≤ 26) :
    edges Q ≤ 123 := by
  have := edge_bound caps small
  rw [twice_edges] at this
  omega

end Erdos151.Order67.Exterior41
