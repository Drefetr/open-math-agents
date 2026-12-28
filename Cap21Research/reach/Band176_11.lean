import Tables176
import ReachSelector176

namespace Erdos151.Cap21.Reach
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests108 : List (List ℕ) := [[1], [1], [1], [1], [1], [5], [5], [5], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26, 84], [6, 84, 26], [84, 6, 26], [5, 18, 26, 6], [5, 18, 26, 45], [5, 7, 18], [5, 7, 84, 18], [7, 84], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem support108 : Certified choose → ∀ k, 20+k ≤ 108 → Row 108 k := by
  have ok : bandCheck choose 108 0 tests108 := by decide +kernel
  have sz : tests108.length = 89 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support108

private def tests109 : List (List ℕ) := [[1], [1], [1], [1], [1], [5], [5], [5], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [84, 6, 79, 26], [5, 18, 26, 84, 45], [5, 7, 18], [84, 7, 5], [7, 84], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem support109 : Certified choose → ∀ k, 20+k ≤ 109 → Row 109 k := by
  have ok : bandCheck choose 109 0 tests109 := by decide +kernel
  have sz : tests109.length = 90 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support109

private def tests110 : List (List ℕ) := [[1], [1], [1], [1], [1], [5], [5], [5], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [79, 6, 26], [84, 18, 7, 5], [84, 7, 18, 5], [84, 7, 5], [7, 5], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem support110 : Certified choose → ∀ k, 20+k ≤ 110 → Row 110 k := by
  have ok : bandCheck choose 110 0 tests110 := by decide +kernel
  have sz : tests110.length = 91 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support110

private def tests111 : List (List ℕ) := [[1], [1], [1], [1], [1], [5], [5], [5], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [79, 6, 26, 1], [84, 7, 79], [7, 84, 5], [7, 84], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem support111 : Certified choose → ∀ k, 20+k ≤ 111 → Row 111 k := by
  have ok : bandCheck choose 111 0 tests111 := by decide +kernel
  have sz : tests111.length = 92 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support111

private def tests112 : List (List ℕ) := [[1], [1], [1], [1], [1], [5], [5], [5], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [79, 6, 26], [79, 7, 1], [84, 7, 5], [7, 84], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem support112 : Certified choose → ∀ k, 20+k ≤ 112 → Row 112 k := by
  have ok : bandCheck choose 112 0 tests112 := by decide +kernel
  have sz : tests112.length = 93 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support112

private def tests113 : List (List ℕ) := [[1], [1], [1], [1], [5], [5], [5], [5], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [79, 7], [79, 7, 84], [7, 84], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem support113 : Certified choose → ∀ k, 20+k ≤ 113 → Row 113 k := by
  have ok : bandCheck choose 113 0 tests113 := by decide +kernel
  have sz : tests113.length = 94 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support113

private def tests114 : List (List ℕ) := [[1], [1], [1], [1], [5], [5], [5], [5], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [79, 7], [79, 7], [7, 79], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem support114 : Certified choose → ∀ k, 20+k ≤ 114 → Row 114 k := by
  have ok : bandCheck choose 114 0 tests114 := by decide +kernel
  have sz : tests114.length = 95 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support114

private def tests115 : List (List ℕ) := [[1], [1], [1], [1], [5], [5], [5], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 26], [6, 7], [79, 7], [7, 79], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem support115 : Certified choose → ∀ k, 20+k ≤ 115 → Row 115 k := by
  have ok : bandCheck choose 115 0 tests115 := by decide +kernel
  have sz : tests115.length = 96 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support115


end Erdos151.Cap21.Reach
