import Tables177
import CappedSelector177

namespace Erdos151.Cap21.Capped
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests76 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [1], [1], [18], [18], [18], [18], [18], [72], [72, 13], [72, 13], [72, 24], [72, 24], [72, 24], [35, 24], [39, 18, 24], [39, 18, 24], [39, 18, 24], [39, 18, 24], [39, 18, 24], [39, 18, 24], [11, 24, 18], [11, 18, 24], [11, 18, 24], [11, 54, 24], [11, 104, 91, 26, 42], [11, 104, 91, 42], [11, 93, 66, 104, 26, 97], [11, 22, 56, 73, 88], [11, 87, 88, 53], [75, 87, 88, 53], [75, 33, 74], [33, 39, 74], [33, 7], [33, 7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support76 : Certified choose → ∀ k, 20+k ≤ 76 → Row 76 k := by
  have ok : bandCheck choose 76 0 tests76 := by decide +kernel
  have sz : tests76.length = 57 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support76

private def tests77 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [1], [1], [1], [18], [18], [18], [18], [18], [72], [72, 13], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24, 1], [35, 24], [39, 18, 24], [39, 18, 24], [39, 18, 24], [39, 18, 24], [35, 24, 39, 18], [35, 24, 39, 18], [35, 24, 39, 18], [35, 24, 18, 39], [35, 24, 18, 39, 42], [11, 42, 35, 91, 52, 56], [11, 91, 35, 52, 56, 42], [11, 56, 66, 52, 97, 75], [11, 56, 22, 66, 73, 39], [1, 22, 62, 87, 11, 53], [75, 87, 53, 62], [75, 33, 74], [75, 49, 74], [33, 7], [7, 33], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support77 : Certified choose → ∀ k, 20+k ≤ 77 → Row 77 k := by
  have ok : bandCheck choose 77 0 tests77 := by decide +kernel
  have sz : tests77.length = 58 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support77

private def tests78 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [1], [1], [1], [18], [18], [18], [18], [18], [72], [72], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24], [35, 24, 18], [35, 24, 18], [35, 24, 1, 18], [39, 18, 24], [35, 24, 18, 39], [35, 24, 18], [35, 24, 18], [35, 24, 18], [35, 24, 18], [35, 42, 18, 34], [35, 42, 52, 91], [39, 35, 42, 52, 91], [39, 52, 97, 11, 91, 56], [1, 56, 75, 73, 62], [1, 22, 62, 53, 56], [75, 87, 53, 62], [75, 33, 74], [75, 49, 74], [33, 7, 39], [7, 33], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support78 : Certified choose → ∀ k, 20+k ≤ 78 → Row 78 k := by
  have ok : bandCheck choose 78 0 tests78 := by decide +kernel
  have sz : tests78.length = 59 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support78

private def tests79 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [1], [1], [1], [18], [18], [18], [18], [18], [72], [72], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24], [35, 24, 18], [35, 24, 18], [35, 24, 18], [35, 42, 24, 18], [35, 42, 24, 18], [35, 24, 18], [35, 42, 24, 18], [35, 42, 24, 18], [35, 42, 34, 18], [35, 42, 34, 52], [35, 1, 42, 52, 34], [1, 52, 97, 11, 34, 56], [1, 56, 11, 62, 53], [75, 1, 53, 62, 22, 56], [75, 100, 22, 62, 56], [75, 33, 74], [75, 49, 74], [75, 7], [7, 33], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support79 : Certified choose → ∀ k, 20+k ≤ 79 → Row 79 k := by
  have ok : bandCheck choose 79 0 tests79 := by decide +kernel
  have sz : tests79.length = 60 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support79

private def tests80 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [1], [1], [1], [18], [18], [18], [18], [18], [72], [72], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24], [35, 34, 18], [35, 24, 18], [35, 42, 24, 18], [35, 42, 24, 18], [35, 42, 34, 18], [35, 42, 34, 18], [35, 42, 34, 18], [35, 42, 34, 18], [35, 42, 34, 18], [35, 42, 34, 52], [35, 42, 34, 52], [1, 52, 34, 56, 97, 11], [1, 52, 79, 56, 53], [75, 53, 22, 62, 1, 38], [75, 85, 43, 53], [75, 33, 74], [75, 49, 74], [75, 7], [7, 33], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support80 : Certified choose → ∀ k, 20+k ≤ 80 → Row 80 k := by
  have ok : bandCheck choose 80 0 tests80 := by decide +kernel
  have sz : tests80.length = 61 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support80

private def tests81 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [1], [1], [1], [1], [18], [18], [18], [18], [72], [72], [72], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24], [35, 58, 18], [35, 42, 24, 18], [35, 42, 58, 18], [35, 42, 34, 18], [35, 34, 18], [35, 42, 34, 18], [35, 42, 34, 18], [35, 42, 34, 18], [35, 42, 34, 52], [35, 42, 34, 52], [1, 52, 34, 38, 67], [1, 52, 79, 38, 67], [75, 38, 53, 62, 1], [75, 43, 85], [75, 85, 43, 49], [75, 49, 74], [75, 7], [7, 1], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support81 : Certified choose → ∀ k, 20+k ≤ 81 → Row 81 k := by
  have ok : bandCheck choose 81 0 tests81 := by decide +kernel
  have sz : tests81.length = 62 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support81

private def tests82 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [1], [1], [1], [1], [18], [18], [18], [72], [72], [72], [72], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24], [35, 58, 18], [35, 58, 18], [35, 34, 18], [35, 34, 18], [35, 34, 18], [35, 34, 18], [35, 34, 84, 42], [35, 34, 42, 52], [35, 34, 42, 52], [35, 34, 1, 52, 38], [1, 52, 67, 79], [75, 38, 53, 43], [75, 43, 85], [75, 85, 43, 49], [75, 49, 74], [75, 7], [75, 7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support82 : Certified choose → ∀ k, 20+k ≤ 82 → Row 82 k := by
  have ok : bandCheck choose 82 0 tests82 := by decide +kernel
  have sz : tests82.length = 63 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support82

private def tests83 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [1], [1], [1], [1], [18], [18], [18], [72], [72], [72], [72], [72, 24], [72, 24], [72, 24], [72, 24], [72, 24], [72, 34], [72, 34], [72, 34, 1], [35, 34, 18], [35, 34, 18], [35, 34, 18], [35, 34, 18], [35, 34, 18], [35, 34, 84], [35, 58, 84], [35, 34, 84], [35, 34, 38, 52, 1], [1, 52, 67, 79], [75, 38, 43, 83], [75, 43, 85], [75, 85, 43, 49], [75, 49, 7], [75, 7, 33], [75, 7], [7, 1], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7], [7]]
theorem support83 : Certified choose → ∀ k, 20+k ≤ 83 → Row 83 k := by
  have ok : bandCheck choose 83 0 tests83 := by decide +kernel
  have sz : tests83.length = 64 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support83


end Erdos151.Cap21.Capped
