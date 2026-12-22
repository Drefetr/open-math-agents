import order67_lean.lowerprices.P26_excess
import order67_lean.lowerprices.Domain

namespace Erdos151.Order67.LowerPrices.Negative
open P26_excess

-- A legal, tight vertex of the first price. Its equality rates may be negative.
def p : Key := ⟨9,8,false,false⟩
theorem in_groups : p ∈ groups := mem_groups (d := 13) (r := 3) (by decide) (by decide +kernel)
example : (13,3) ∈ variants p ∧ vertexBill book p 13 3 = 138 := by
  decide +kernel

-- A nonzero inequality rate cannot be replaced by its negative.
example : book.flow = 891167 ∧ book.low < 0 ∧ book.high < 0 := by decide +kernel
example : ¬ ∃ bad : Nat, (bad : Int) = -(book.flow : Int) := by
  have h : book.flow = 891167 := by decide +kernel
  omega

def under : Book := { book with f := { book.f with vertex := 137 } }
example : ¬ Checked under := by
  intro h
  have ok := h.single p in_groups
  rw [show localTest under p = false by decide +kernel] at ok
  contradiction

example : book.gap = -984138998 ∧ book.f.correction = 200412 ∧
    book.upper ≠ book.gap + 200411 ∧
    book.upper ≠ book.gap + (book.f.correction - book.f.vertex) := by decide +kernel

-- Removing this key invalidates total coverage, even if every retained rate passes.
example : ¬ (∀ q ∈ groups, q ∈ groups.filter (fun x => decide (x ≠ p))) := by
  intro h
  exact (of_decide_eq_true (List.mem_filter.mp (h p in_groups)).2) rfl

end Erdos151.Order67.LowerPrices.Negative
