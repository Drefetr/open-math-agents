import Tables175
import PrioritySelector175

namespace Erdos151.Cap21.Priority
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests36 : List (List ℕ) := [[14], [14], [14], [28], [28, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [42, 6, 20, 4, 39], [4, 6, 14, 39], [14, 43, 6, 39, 29], [14, 29, 43, 20], [14, 29, 43, 20]]
theorem support36 : Certified choose → ∀ k, 20+k ≤ 36 → Row 36 k := by
  have ok : bandCheck choose 36 0 tests36 := by decide +kernel
  have sz : tests36.length = 17 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support36

private def tests37 : List (List ℕ) := [[14], [14], [14], [28], [43, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 6, 39, 14], [4, 6, 39], [4, 6, 14, 39, 43], [4, 6, 14, 20, 29, 39], [4, 29, 14, 20], [4, 29, 14, 20]]
theorem support37 : Certified choose → ∀ k, 20+k ≤ 37 → Row 37 k := by
  have ok : bandCheck choose 37 0 tests37 := by decide +kernel
  have sz : tests37.length = 18 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support37

private def tests38 : List (List ℕ) := [[14], [14], [14], [28], [28, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 6, 20], [4, 6, 39], [4, 6, 20, 39], [4, 6, 20, 14, 39], [4, 29, 20, 14, 6], [4, 29, 14, 20], [4, 29, 20, 14]]
theorem support38 : Certified choose → ∀ k, 20+k ≤ 38 → Row 38 k := by
  have ok : bandCheck choose 38 0 tests38 := by decide +kernel
  have sz : tests38.length = 19 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support38

private def tests39 : List (List ℕ) := [[14], [14], [14], [28], [28, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 6, 20], [4, 6, 39], [4, 6, 20, 39], [4, 6, 20, 39], [4, 6, 20, 29, 39], [4, 29, 20, 14, 6], [4, 29, 20], [4, 29, 14, 20]]
theorem support39 : Certified choose → ∀ k, 20+k ≤ 39 → Row 39 k := by
  have ok : bandCheck choose 39 0 tests39 := by decide +kernel
  have sz : tests39.length = 20 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support39

private def tests40 : List (List ℕ) := [[14], [14], [14], [28], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 6, 20], [4, 6, 10], [4, 6, 20, 10], [4, 6, 20, 10], [4, 6, 20, 10], [4, 6, 20, 10, 29], [4, 29, 20, 6], [4, 29, 14, 20], [14, 29, 4, 20]]
theorem support40 : Certified choose → ∀ k, 20+k ≤ 40 → Row 40 k := by
  have ok : bandCheck choose 40 0 tests40 := by decide +kernel
  have sz : tests40.length = 21 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support40

private def tests41 : List (List ℕ) := [[14], [14], [28], [28], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 6, 20], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10, 20], [4, 6, 10, 20], [4, 6, 20, 10, 29], [4, 29, 14, 20, 6], [14, 29, 4, 20, 6], [14, 29, 4, 20]]
theorem support41 : Certified choose → ∀ k, 20+k ≤ 41 → Row 41 k := by
  have ok : bandCheck choose 41 0 tests41 := by decide +kernel
  have sz : tests41.length = 22 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support41

private def tests42 : List (List ℕ) := [[14], [14], [28], [4], [38], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 6, 20], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10, 20], [4, 6, 10, 20, 29], [4, 6, 24, 20, 29, 10], [14, 4, 6, 20, 29, 10], [14, 29, 4, 20, 6], [14, 29, 4, 20, 6]]
theorem support42 : Certified choose → ∀ k, 20+k ≤ 42 → Row 42 k := by
  have ok : bandCheck choose 42 0 tests42 := by decide +kernel
  have sz : tests42.length = 23 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support42

private def tests43 : List (List ℕ) := [[14], [14], [2], [4], [38], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 35], [4, 6, 20], [4, 6, 20], [4, 6, 10], [4, 6, 10], [4, 6, 10, 20], [4, 6, 10, 20], [4, 6, 10, 20], [4, 6, 20, 10, 29], [4, 6, 24, 20, 10, 29], [24, 4, 6, 39, 29], [24, 6, 4, 39], [4, 6, 14, 39]]
theorem support43 : Certified choose → ∀ k, 20+k ≤ 43 → Row 43 k := by
  have ok : bandCheck choose 43 0 tests43 := by decide +kernel
  have sz : tests43.length = 24 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support43


end Erdos151.Cap21.Priority
