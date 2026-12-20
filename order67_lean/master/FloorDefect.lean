import order67_lean.master.FloorWindow

/-! Two improvements to the lower endpoint in the Ramsey comparison.
Work on the same label set as the comparison. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey
open scoped Classical

namespace Sparse
variable {F : Host} {P : Set67} {v x y z : V}

theorem defect (h : ∀ i, P i → into F P i ≤ 6) :
    bill F P (short 6) = 6*(count P : Int) - mass F P P := by
  unfold bill mass
  rw [Int.mul_comm,← total_keep,← total_sub]
  apply total_congr
  intro i
  by_cases hi : P i
  · have := h i hi
    simp only [keep,if_pos hi,short]
    omega
  simp [keep,hi]

theorem order39 {row next : List Nat} (seed : ∀ d : Nat, 2 ≤ d → d ≤ 5 →
    116 < val row (38-d) + 6*d - 2 + (6-d))
    (h : FloorWindow F P 10 39 116 110 row next) : False := by
  have six (i) (hi : P i) : into F P i ≤ 6 := by have := h.degrees i hi; omega
  have eq := defect six
  rw [h.order,h.size] at eq
  have all : ∀ i, P i → 6 ≤ (into F P i : Int) := by
    intro i hi
    apply Int.le_of_not_gt
    intro bad
    have := seed (into F P i) (h.degrees i hi).1 (by omega)
    have s := deficitAt (F := F) hi 6
    unfold short at s eq
    have u := h.localBound i hi
    change _ + (val row (38-into F P i) : Int) ≤ _ at u
    omega
  have := uniform_lo F P 6 all
  rw [h.order,h.size] at this
  omega

end Sparse
end Erdos151.Order67.Master
