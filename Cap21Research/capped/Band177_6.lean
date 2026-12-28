import Tables177
import CappedSelector177

namespace Erdos151.Cap21.Capped
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests68 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [18], [18], [18], [18], [90, 6], [72, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 24], [90, 24, 18], [90, 24, 14], [90, 76, 14], [90, 76, 14], [90, 76, 36], [90, 76, 36], [90, 36, 76], [90, 36, 13, 31, 76], [90, 36, 50, 14, 31], [11, 105, 31, 50, 3, 36], [11, 105, 31, 27, 23], [11, 23, 50, 105, 31], [11, 23, 50, 31, 41], [11, 23, 27, 31], [11, 41, 27, 47, 31], [11, 41, 27, 47, 96], [11, 41, 82, 47], [11, 41, 82, 47, 3], [39, 41, 99], [11, 99], [11, 99], [33, 99], [99, 3], [99], [99], [99], [99], [99], [82], [82]]
theorem support68 : Certified choose → ∀ k, 20+k ≤ 68 → Row 68 k := by
  have ok : bandCheck choose 68 0 tests68 := by decide +kernel
  have sz : tests68.length = 49 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support68

private def tests69 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [18], [18], [18], [18], [72, 6], [72, 6], [72, 6], [90, 6], [90, 6], [90, 6], [90, 24], [90, 24], [90, 24, 14], [90, 76, 14], [90, 76, 14], [90, 76, 36], [90, 76, 36], [90, 76, 36], [90, 36, 76, 50, 69], [90, 86, 50, 69], [11, 105, 50, 36, 31], [11, 105, 50, 31, 23], [11, 105, 50, 31, 23], [11, 105, 50, 31, 23], [11, 41, 50, 37, 31, 78], [11, 93, 94, 27, 23, 26], [11, 47, 27, 26, 78], [11, 82, 47, 108], [11, 47, 82, 26], [11, 99, 108], [11, 99, 26], [75, 99], [33, 99], [99, 3], [99], [99], [99], [99], [99], [82], [82], [82]]
theorem support69 : Certified choose → ∀ k, 20+k ≤ 69 → Row 69 k := by
  have ok : bandCheck choose 69 0 tests69 := by decide +kernel
  have sz : tests69.length = 50 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support69

private def tests70 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [18], [18], [18], [18], [18], [72, 6], [72, 6], [72, 6], [90, 6], [90, 24], [90, 24], [90, 24], [90, 24, 14], [90, 24, 14], [90, 76, 14], [90, 76, 36], [90, 76, 36], [90, 76, 36], [90, 36, 76, 69], [90, 36, 50, 105, 69], [11, 105, 50, 36, 69], [11, 105, 50, 69, 54], [11, 105, 50, 69, 54], [11, 50, 93, 37, 31, 26], [11, 93, 37, 50, 78, 94], [11, 93, 94, 101, 47], [11, 47, 78, 57, 26], [11, 47, 26, 82, 71], [11, 47, 99, 26], [11, 99, 26, 47], [11, 99, 26], [75, 99], [33, 99], [99, 3], [99], [99], [99], [99], [99], [99], [82], [82], [82]]
theorem support70 : Certified choose → ∀ k, 20+k ≤ 70 → Row 70 k := by
  have ok : bandCheck choose 70 0 tests70 := by decide +kernel
  have sz : tests70.length = 51 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support70

private def tests71 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [18], [18], [18], [18], [18], [72, 6], [72, 6], [72, 6], [90, 6], [90, 24], [90, 24], [90, 24], [90, 24, 14], [90, 24, 14], [90, 24, 14], [90, 24, 36], [90, 36, 24], [90, 36, 24, 14], [90, 24, 36, 105], [11, 105, 24, 36], [11, 105, 24, 36], [11, 105, 24, 50, 54, 69], [11, 93, 50, 69, 54, 98], [11, 93, 50, 37, 98], [11, 93, 37, 46, 94, 98], [26, 47, 101, 94], [11, 47, 57, 78, 94], [11, 47, 26, 71, 88], [11, 47, 99, 26, 71], [11, 33, 99], [11, 99, 33], [75, 99], [33, 99], [7, 3], [7], [99], [99], [99], [99], [99], [7], [7], [7], [7]]
theorem support71 : Certified choose → ∀ k, 20+k ≤ 71 → Row 71 k := by
  have ok : bandCheck choose 71 0 tests71 := by decide +kernel
  have sz : tests71.length = 52 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support71

private def tests72 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [18], [18], [18], [18], [18], [72, 6], [72, 6], [72, 6], [72, 6], [90, 24], [90, 24], [90, 24], [90, 24, 14], [90, 24, 14], [90, 24, 14], [90, 24, 36], [90, 24, 54], [90, 24, 54], [90, 24, 54], [11, 24, 54], [11, 24, 54], [11, 24, 54, 69, 26], [11, 54, 69, 46, 26], [11, 37, 46, 26, 69], [26, 37, 46, 63], [26, 109, 101, 63], [26, 57, 47, 22, 3, 63], [11, 22, 71, 57, 87], [11, 71, 26, 22, 88, 87], [11, 33, 71, 74], [75, 33, 71, 74], [33, 99, 11], [33, 99], [33, 99], [7], [7], [99], [99], [99], [99], [7], [7], [7], [7], [7]]
theorem support72 : Certified choose → ∀ k, 20+k ≤ 72 → Row 72 k := by
  have ok : bandCheck choose 72 0 tests72 := by decide +kernel
  have sz : tests72.length = 53 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support72

private def tests73 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [1], [18], [18], [18], [18], [18], [72], [72, 6], [72, 6], [72, 24], [72, 24], [90, 24], [90, 24], [90, 24], [90, 24, 14], [90, 24, 14], [90, 24, 18, 3], [11, 24, 54], [11, 54, 24], [11, 54, 24], [11, 54, 24], [11, 54, 24], [11, 54, 24], [11, 54, 46, 69], [11, 37, 46, 26, 69], [26, 37, 46, 63], [26, 109, 101, 63], [26, 57, 22, 109, 63], [11, 22, 71, 57, 87], [11, 22, 71, 57, 87], [75, 33, 71, 74, 3], [75, 33, 71, 74], [33, 7, 11], [33, 7], [7, 3], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support73 : Certified choose → ∀ k, 20+k ≤ 73 → Row 73 k := by
  have ok : bandCheck choose 73 0 tests73 := by decide +kernel
  have sz : tests73.length = 54 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support73

private def tests74 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [1], [18], [18], [18], [18], [18], [18], [72, 6], [72, 6], [72, 24], [72, 24], [72, 24, 1], [90, 24], [90, 24], [90, 24, 18, 3], [11, 24, 18], [11, 24, 18], [11, 24, 18], [11, 24, 18], [11, 54, 24], [11, 24, 54], [11, 54, 24], [11, 54, 24], [11, 54, 46, 69], [11, 37, 46, 26, 63], [26, 37, 46, 63], [26, 63, 46, 93, 37], [26, 57, 22, 56, 63], [11, 22, 71, 57, 87], [11, 22, 71, 57, 87], [75, 33, 74], [75, 33, 71, 74], [33, 7, 11], [33, 7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support74 : Certified choose → ∀ k, 20+k ≤ 74 → Row 74 k := by
  have ok : bandCheck choose 74 0 tests74 := by decide +kernel
  have sz : tests74.length = 55 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support74

private def tests75 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [1], [18], [18], [18], [18], [18], [18], [72, 6], [72, 6], [72, 24], [72, 24], [72, 24], [90, 24], [11, 24, 90], [11, 24, 18], [39, 18, 24], [11, 24, 18, 3], [11, 24, 18, 3], [11, 18, 24], [11, 24, 18], [11, 24, 18], [11, 24, 18], [11, 18, 24], [11, 54, 46, 42], [11, 37, 46, 26, 42], [11, 37, 46, 97], [11, 93, 37, 46, 97], [11, 22, 56, 73, 88], [11, 22, 88, 87, 53], [11, 22, 100, 88, 87], [75, 33, 74], [33, 11, 74], [33, 7], [33, 7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support75 : Certified choose → ∀ k, 20+k ≤ 75 → Row 75 k := by
  have ok : bandCheck choose 75 0 tests75 := by decide +kernel
  have sz : tests75.length = 56 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support75


end Erdos151.Cap21.Capped
