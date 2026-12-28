import Tables177
import CappedSelector177

namespace Erdos151.Cap21.Capped
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests100 : List (List ℕ) := [[3], [3], [1], [1], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [65], [65], [65], [60, 65], [60, 65], [60, 65], [106, 2], [106, 2, 1], [2, 1], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [4], [4], [4], [4], [4], [4], [4], [2], [2], [2], [2]]
theorem support100 : Certified choose → ∀ k, 20+k ≤ 100 → Row 100 k := by
  have ok : bandCheck choose 100 0 tests100 := by decide +kernel
  have sz : tests100.length = 81 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support100

private def tests101 : List (List ℕ) := [[3], [3], [1], [1], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [65], [65], [60, 65], [60, 65], [60, 65], [106, 2], [2, 1], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [4], [4], [4], [4], [4], [4], [4], [2], [2], [2], [2], [2]]
theorem support101 : Certified choose → ∀ k, 20+k ≤ 101 → Row 101 k := by
  have ok : bandCheck choose 101 0 tests101 := by decide +kernel
  have sz : tests101.length = 82 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support101

private def tests102 : List (List ℕ) := [[3], [3], [1], [1], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [65], [65], [60, 65], [60, 65], [60, 65], [2, 1], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [4], [4], [4], [4], [4], [4], [4], [2], [2], [2], [2], [2], [2]]
theorem support102 : Certified choose → ∀ k, 20+k ≤ 102 → Row 102 k := by
  have ok : bandCheck choose 102 0 tests102 := by decide +kernel
  have sz : tests102.length = 83 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support102

private def tests103 : List (List ℕ) := [[3], [3], [1], [1], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [65], [60, 65], [60, 65], [60, 65], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [4], [4], [4], [4], [4], [4], [4], [2], [2], [2], [2], [2], [2], [2]]
theorem support103 : Certified choose → ∀ k, 20+k ≤ 103 → Row 103 k := by
  have ok : bandCheck choose 103 0 tests103 := by decide +kernel
  have sz : tests103.length = 84 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support103

private def tests104 : List (List ℕ) := [[3], [3], [1], [1], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [65], [60, 65], [60, 65], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [4], [4], [4], [4], [4], [4], [4], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem support104 : Certified choose → ∀ k, 20+k ≤ 104 → Row 104 k := by
  have ok : bandCheck choose 104 0 tests104 := by decide +kernel
  have sz : tests104.length = 85 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support104

private def tests105 : List (List ℕ) := [[3], [3], [1], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [65], [60, 65], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [4], [4], [4], [4], [4], [4], [4], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem support105 : Certified choose → ∀ k, 20+k ≤ 105 → Row 105 k := by
  have ok : bandCheck choose 105 0 tests105 := by decide +kernel
  have sz : tests105.length = 86 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support105

private def tests106 : List (List ℕ) := [[3], [1], [1], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [4], [4], [4], [4], [4], [4], [4], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem support106 : Certified choose → ∀ k, 20+k ≤ 106 → Row 106 k := by
  have ok : bandCheck choose 106 0 tests106 := by decide +kernel
  have sz : tests106.length = 87 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support106

private def tests107 : List (List ℕ) := [[3], [1], [1], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [4], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [4], [4], [4], [4], [4], [4], [4], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2], [2]]
theorem support107 : Certified choose → ∀ k, 20+k ≤ 107 → Row 107 k := by
  have ok : bandCheck choose 107 0 tests107 := by decide +kernel
  have sz : tests107.length = 88 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support107


end Erdos151.Cap21.Capped
