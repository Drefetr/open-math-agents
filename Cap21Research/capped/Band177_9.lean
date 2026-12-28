import Tables177
import CappedSelector177

namespace Erdos151.Cap21.Capped
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests92 : List (List ℕ) := [[3], [3], [3], [3], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [72], [72, 4], [72, 4], [72, 20], [72, 20], [72, 20], [72, 20, 15], [72, 20, 15], [72, 20], [72, 20], [72, 20], [9, 20, 72], [9, 20, 16, 29], [9, 20, 16, 29], [9, 20, 29, 16], [9, 29, 20, 70], [9, 20, 29], [16, 70, 40, 1], [16, 64, 29], [9, 29, 95], [9, 55, 21], [9, 55, 95, 80], [9, 80, 21], [55, 21, 1], [55, 21], [55, 21], [55, 21], [80, 7, 55], [80, 7], [21], [21], [21], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [4], [4], [4]]
theorem support92 : Certified choose → ∀ k, 20+k ≤ 92 → Row 92 k := by
  have ok : bandCheck choose 92 0 tests92 := by decide +kernel
  have sz : tests92.length = 73 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support92

private def tests93 : List (List ℕ) := [[3], [3], [3], [3], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [72, 4], [72, 4], [72, 4], [72, 20], [72, 20], [72, 20], [72, 20], [72, 20], [72, 20], [9, 72, 20], [9, 20, 72, 16], [9, 20, 16, 29], [9, 20, 16, 29], [9, 20, 29], [9, 20, 29], [9, 20, 29], [16, 64, 29, 1, 70], [16, 64], [9, 29, 51, 64], [9, 21, 16], [9, 80, 21], [9, 21, 80], [9, 21], [9, 21], [55, 21, 1], [55, 21], [80, 21], [21], [21], [21], [21], [21], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [4], [4], [4], [4]]
theorem support93 : Certified choose → ∀ k, 20+k ≤ 93 → Row 93 k := by
  have ok : bandCheck choose 93 0 tests93 := by decide +kernel
  have sz : tests93.length = 74 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support93

private def tests94 : List (List ℕ) := [[3], [3], [3], [3], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [72, 4], [72, 4], [72, 4], [72, 20], [72, 20], [72, 20], [72, 20], [72, 20], [9, 20, 72], [9, 20, 16], [9, 20, 16], [9, 20, 16], [9, 20, 16, 29], [9, 20, 16, 29], [9, 20, 60], [9, 29, 48], [9, 29, 64, 80], [9, 80, 16, 21], [9, 21], [9, 21, 80], [9, 21], [9, 21], [80, 9, 21], [80, 1, 21], [80, 21], [21, 80], [21], [21], [21], [21], [21], [21], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [4], [4], [4], [4], [4]]
theorem support94 : Certified choose → ∀ k, 20+k ≤ 94 → Row 94 k := by
  have ok : bandCheck choose 94 0 tests94 := by decide +kernel
  have sz : tests94.length = 75 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support94

private def tests95 : List (List ℕ) := [[3], [3], [3], [3], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [72, 4], [72, 4], [72, 4], [72, 4], [72, 4], [72, 20], [72, 20], [1, 20, 106], [9, 65, 1, 106], [9, 65, 106], [9, 65, 16], [9, 20, 60], [9, 20, 60], [106, 20, 60, 1], [9, 48, 16], [9, 29, 48, 80], [9, 80, 21], [9, 21], [9, 21], [9, 21], [9, 21], [80, 9, 21], [80, 21], [80, 21], [21, 80], [21], [21], [21], [21], [21], [21], [21], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [4], [4], [4], [4], [4], [4]]
theorem support95 : Certified choose → ∀ k, 20+k ≤ 95 → Row 95 k := by
  have ok : bandCheck choose 95 0 tests95 := by decide +kernel
  have sz : tests95.length = 76 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support95

private def tests96 : List (List ℕ) := [[3], [3], [3], [3], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4, 1], [72, 4], [72, 4], [72, 4], [72, 1, 4], [106, 4, 1], [106, 4], [106, 65], [106, 65], [106, 65], [106, 65, 60], [106, 20, 60], [106, 20, 60], [9, 48, 16], [9, 48, 29], [9, 80, 21], [9, 21], [9, 21], [9, 21], [9, 21], [80, 9, 21], [80, 21, 1], [80, 21], [80, 21], [21], [21], [21], [21], [21], [21], [21], [21], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [4], [4], [4], [4], [4], [4], [4]]
theorem support96 : Certified choose → ∀ k, 20+k ≤ 96 → Row 96 k := by
  have ok : bandCheck choose 96 0 tests96 := by decide +kernel
  have sz : tests96.length = 77 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support96

private def tests97 : List (List ℕ) := [[3], [3], [3], [1], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [72, 4], [106, 4], [106, 4], [106, 4], [106, 4], [106, 65], [106, 65], [106, 65], [106, 65], [106, 48, 60], [60, 48], [106, 48], [9, 48, 60], [9, 80, 21], [9, 21], [9, 2], [9, 21], [9, 21], [80, 9, 21], [80, 21, 1], [80, 21], [80, 21], [21], [21], [21], [21], [21], [21], [21], [21], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [4], [4], [4], [4], [4], [4], [4], [2]]
theorem support97 : Certified choose → ∀ k, 20+k ≤ 97 → Row 97 k := by
  have ok : bandCheck choose 97 0 tests97 := by decide +kernel
  have sz : tests97.length = 78 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support97

private def tests98 : List (List ℕ) := [[3], [3], [3], [1], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4, 1], [60, 4], [60, 65], [60, 65], [60, 65], [60, 48], [60, 48], [106, 48], [106, 80, 48], [9, 80, 21], [9, 21], [9, 2], [9, 21], [2, 1], [2, 9], [2, 1], [2], [2], [21], [21], [21], [21], [21], [21], [21], [21], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [4], [4], [4], [4], [4], [4], [4], [2], [2]]
theorem support98 : Certified choose → ∀ k, 20+k ≤ 98 → Row 98 k := by
  have ok : bandCheck choose 98 0 tests98 := by decide +kernel
  have sz : tests98.length = 79 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support98

private def tests99 : List (List ℕ) := [[3], [3], [3], [1], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [65], [65], [65], [60, 65], [60, 65], [60, 48], [106, 48, 60], [106, 2], [9, 2], [9, 2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [4], [4], [4], [4], [4], [4], [4], [2], [2], [2]]
theorem support99 : Certified choose → ∀ k, 20+k ≤ 99 → Row 99 k := by
  have ok : bandCheck choose 99 0 tests99 := by decide +kernel
  have sz : tests99.length = 80 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support99


end Erdos151.Cap21.Capped
