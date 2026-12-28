import Tables177
import CappedSelector177

namespace Erdos151.Cap21.Capped
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests84 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [1], [1], [1], [1], [18], [18], [72], [72], [72], [72], [72], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24], [72, 34], [72, 34], [72, 34], [72, 34], [35, 58, 18], [35, 34, 18], [35, 34, 18], [35, 34, 18], [35, 34, 84], [35, 58, 84], [35, 34, 84], [35, 34, 38], [1, 38, 35, 67, 89], [9, 38, 43, 83], [9, 43, 38, 16], [9, 85, 43, 49], [9, 49, 16, 32], [9, 49, 7], [9, 7], [55, 7, 1], [55, 7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support84 : Certified choose → ∀ k, 20+k ≤ 84 → Row 84 k := by
  have ok : bandCheck choose 84 0 tests84 := by decide +kernel
  have sz : tests84.length = 65 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support84

private def tests85 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [1], [1], [1], [1], [18], [18], [72], [72], [72], [72], [72], [72], [72, 24], [72, 24], [72, 24], [72, 34], [72, 34], [72, 34], [72, 34], [72, 34], [72, 34], [72, 34, 1], [35, 58], [35, 34, 15], [35, 34, 84], [35, 58, 84], [35, 34, 84], [35, 34, 38], [9, 38, 67, 89], [9, 38, 43, 83], [9, 43, 29], [9, 85, 43, 83], [9, 55, 32, 49], [9, 55, 49, 32], [9, 7, 55], [55, 7], [55, 7], [55, 7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support85 : Certified choose → ∀ k, 20+k ≤ 85 → Row 85 k := by
  have ok : bandCheck choose 85 0 tests85 := by decide +kernel
  have sz : tests85.length = 66 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support85

private def tests86 : List (List ℕ) := [[3], [3], [3], [3], [3], [1], [1], [1], [1], [1], [18], [35], [72], [72], [72], [72], [72], [72], [72, 24], [72, 24], [72, 34], [72, 34], [72, 34], [72, 34], [72, 34], [72, 34], [72, 34], [72, 34], [35, 58], [35, 58], [35, 34, 84], [35, 58, 84], [35, 15, 34, 84], [35, 34, 110], [9, 110, 67, 89], [9, 38, 40, 83], [9, 29, 43, 83], [9, 55, 83, 32], [9, 32, 55], [9, 32, 55], [9, 55, 32], [55, 7], [55, 7], [55, 7], [55, 7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support86 : Certified choose → ∀ k, 20+k ≤ 86 → Row 86 k := by
  have ok : bandCheck choose 86 0 tests86 := by decide +kernel
  have sz : tests86.length = 67 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support86

private def tests87 : List (List ℕ) := [[3], [3], [3], [3], [3], [1], [1], [1], [1], [1], [1], [35], [72], [72], [72], [72], [72], [72], [72, 24], [72, 20], [72, 34], [72, 34], [72, 34], [72, 34], [72, 34], [72, 34], [72, 34], [72, 34], [35, 58], [35, 58], [35, 58, 84], [35, 58, 84], [35, 15, 34], [35, 110, 34, 102], [9, 110, 102, 103], [9, 102, 40, 16], [9, 29, 111], [9, 55, 32, 51], [9, 32, 55], [9, 32, 55], [55, 32], [55, 32], [55, 7], [55, 7], [55, 7], [55, 7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support87 : Certified choose → ∀ k, 20+k ≤ 87 → Row 87 k := by
  have ok : bandCheck choose 87 0 tests87 := by decide +kernel
  have sz : tests87.length = 68 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support87

private def tests88 : List (List ℕ) := [[3], [3], [3], [3], [3], [1], [1], [1], [1], [1], [1], [35], [72], [72], [72], [72], [72], [72], [72, 15], [72, 20], [72, 20], [72, 34], [72, 34], [72, 58], [72, 58], [72, 58], [72, 58], [72, 58], [35, 58, 15], [35, 15, 34], [35, 58, 15], [35, 58, 15], [35, 15, 40], [35, 110, 40, 15], [9, 110, 40, 102], [9, 102, 40, 16], [16, 64, 29, 9, 102], [9, 29, 32, 51], [9, 32, 16], [55, 32, 9], [55, 32], [55, 32], [55, 32], [55, 7], [55, 7], [55, 7], [32], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support88 : Certified choose → ∀ k, 20+k ≤ 88 → Row 88 k := by
  have ok : bandCheck choose 88 0 tests88 := by decide +kernel
  have sz : tests88.length = 69 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support88

private def tests89 : List (List ℕ) := [[3], [3], [3], [3], [3], [1], [1], [1], [1], [1], [1], [4], [4], [4], [72], [72], [72], [72], [72], [72, 20], [72, 20], [72, 20], [72, 58], [72, 58], [72, 58], [72, 58], [72, 58], [72, 58], [72, 58, 1], [35, 15, 58], [35, 15, 58], [35, 15, 58], [35, 15, 40], [9, 110, 40, 15], [9, 110, 40, 70], [9, 40, 29], [16, 64, 29, 9, 70], [9, 29, 32], [9, 32, 16], [55, 32], [55, 32], [55, 32], [55, 32], [55, 32], [55, 7], [55, 7], [32], [32], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support89 : Certified choose → ∀ k, 20+k ≤ 89 → Row 89 k := by
  have ok : bandCheck choose 89 0 tests89 := by decide +kernel
  have sz : tests89.length = 70 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support89

private def tests90 : List (List ℕ) := [[3], [3], [3], [3], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [72], [72], [72], [72, 20], [72, 20], [72, 20], [72, 58], [72, 58], [72, 58, 15], [72, 58, 15], [72, 58, 15], [72, 20, 15], [72, 20, 15], [35, 15, 20], [35, 15, 20], [35, 15, 16, 40], [9, 15, 40, 16], [9, 110, 40, 70], [9, 110, 40, 70], [9, 40, 29], [16, 64, 29], [9, 29, 95], [9, 32, 55], [55, 32, 51], [55, 32], [55, 32], [55, 32], [55, 32], [55, 32], [55, 7], [55, 7], [32, 1], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [4]]
theorem support90 : Certified choose → ∀ k, 20+k ≤ 90 → Row 90 k := by
  have ok : bandCheck choose 90 0 tests90 := by decide +kernel
  have sz : tests90.length = 71 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support90

private def tests91 : List (List ℕ) := [[3], [3], [3], [3], [1], [1], [1], [1], [1], [1], [1], [4], [4], [4], [4], [4], [4], [72], [72], [72, 4], [72, 20], [72, 20], [72, 20], [72, 20, 15], [72, 20, 15], [72, 20, 15], [72, 20, 15], [72, 20, 15], [72, 20, 15], [9, 72, 20, 15], [9, 20, 16, 29, 15], [9, 20, 16, 29, 15], [9, 20, 16, 29, 15], [9, 29, 20, 70], [9, 70, 16, 20], [9, 70, 40, 16], [16, 64, 29], [9, 29, 95], [9, 55, 95, 51], [9, 55, 51, 95], [9, 55, 32, 51], [55, 21], [55, 32], [55, 32], [55, 32], [55, 7], [80, 7], [21, 1], [21], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [4], [4]]
theorem support91 : Certified choose → ∀ k, 20+k ≤ 91 → Row 91 k := by
  have ok : bandCheck choose 91 0 tests91 := by decide +kernel
  have sz : tests91.length = 72 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support91


end Erdos151.Cap21.Capped
