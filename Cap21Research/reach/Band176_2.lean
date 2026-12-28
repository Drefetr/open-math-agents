import Tables176
import ReachSelector176

namespace Erdos151.Cap21.Reach
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests36 : List (List ℕ) := [[3], [3], [3], [3], [3], [33], [33, 12], [33, 12, 3], [50, 30], [50, 30], [50, 43], [50, 43], [3, 43, 12, 50], [3, 43, 19, 12], [3, 43, 19, 12], [3, 85, 89, 50], [16, 43, 50, 85, 19]]
theorem support36 : Certified choose → ∀ k, 20+k ≤ 36 → Row 36 k := by
  have ok : bandCheck choose 36 0 tests36 := by decide +kernel
  have sz : tests36.length = 17 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support36

private def tests37 : List (List ℕ) := [[3], [3], [3], [3], [3], [33], [33, 12], [33, 12], [50, 12], [50, 30], [50, 43], [50, 43], [50, 43, 12], [3, 43, 19, 12], [3, 43, 19, 12], [3, 43, 19, 85, 50], [3, 43, 19, 85, 50], [16, 85, 68, 50, 30]]
theorem support37 : Certified choose → ∀ k, 20+k ≤ 37 → Row 37 k := by
  have ok : bandCheck choose 37 0 tests37 := by decide +kernel
  have sz : tests37.length = 18 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support37

private def tests38 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [33, 12], [33, 12], [50, 12], [50, 30], [50, 43], [50, 43], [50, 43], [50, 43, 12], [3, 43, 19, 12], [3, 43, 19, 12], [3, 43, 19, 85, 50], [3, 85, 19, 30, 50], [3, 85, 68, 50, 30, 16]]
theorem support38 : Certified choose → ∀ k, 20+k ≤ 38 → Row 38 k := by
  have ok : bandCheck choose 38 0 tests38 := by decide +kernel
  have sz : tests38.length = 19 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support38

private def tests39 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [19], [33, 12], [50, 12], [50, 30], [50, 43], [50, 43], [50, 43], [50, 71, 19], [50, 43, 12, 19], [3, 43, 19, 12], [3, 43, 19, 85], [3, 85, 19, 30, 50], [3, 85, 19, 30, 50, 68], [3, 68, 85, 30, 50, 16]]
theorem support39 : Certified choose → ∀ k, 20+k ≤ 39 → Row 39 k := by
  have ok : bandCheck choose 39 0 tests39 := by decide +kernel
  have sz : tests39.length = 20 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support39

private def tests40 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [19], [33, 12], [33, 12, 3], [50, 30], [50, 43], [50, 43], [50, 43], [50, 43, 12], [50, 43, 12], [50, 43, 12, 19], [3, 43, 19, 12], [3, 43, 19, 85], [3, 85, 19, 43, 50], [3, 85, 68, 50, 30, 19], [3, 85, 72, 43, 68]]
theorem support40 : Certified choose → ∀ k, 20+k ≤ 40 → Row 40 k := by
  have ok : bandCheck choose 40 0 tests40 := by decide +kernel
  have sz : tests40.length = 21 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support40

private def tests41 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [19], [33, 12], [33, 12], [50, 12], [50, 43], [50, 43], [50, 43], [50, 43, 12], [50, 43, 12], [50, 43, 12, 19], [50, 43, 12, 19], [3, 43, 19, 85], [3, 43, 19, 85, 50], [3, 85, 19, 30, 50, 68], [3, 85, 19, 43, 50, 68], [3, 85, 72, 43, 68]]
theorem support41 : Certified choose → ∀ k, 20+k ≤ 41 → Row 41 k := by
  have ok : bandCheck choose 41 0 tests41 := by decide +kernel
  have sz : tests41.length = 22 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support41

private def tests42 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [19], [33, 12], [33, 12], [50, 12], [50, 43], [50, 43], [50, 43], [50, 43, 12], [50, 43, 12], [50, 43, 12, 19], [50, 43, 12, 19], [50, 43, 12, 19], [3, 43, 19, 85], [3, 85, 19, 30, 50, 54], [3, 85, 19, 43, 50, 89], [3, 85, 72, 43, 50, 68], [3, 72, 85, 43, 68, 16]]
theorem support42 : Certified choose → ∀ k, 20+k ≤ 42 → Row 42 k := by
  have ok : bandCheck choose 42 0 tests42 := by decide +kernel
  have sz : tests42.length = 23 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support42

private def tests43 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [19], [33, 12], [33, 12], [33, 12], [50, 43], [50, 43], [50, 43], [50, 43], [50, 71, 19], [50, 43, 12, 19], [50, 43, 12, 19], [50, 43, 12, 19], [50, 43, 85, 19, 3], [3, 19, 43, 85], [3, 19, 43, 85, 50, 89], [3, 43, 19, 85, 50, 89], [3, 72, 43, 85, 12, 50, 68], [3, 72, 71, 12, 68, 85, 16, 30]]
theorem support43 : Certified choose → ∀ k, 20+k ≤ 43 → Row 43 k := by
  have ok : bandCheck choose 43 0 tests43 := by decide +kernel
  have sz : tests43.length = 24 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support43


end Erdos151.Cap21.Reach
