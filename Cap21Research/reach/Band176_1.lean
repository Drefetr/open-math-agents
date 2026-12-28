import Tables176
import ReachSelector176

namespace Erdos151.Cap21.Reach
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests28 : List (List ℕ) := [[3], [3], [3], [3], [33], [50, 30], [3, 30], [16, 89, 12], [16, 89, 12, 76, 3]]
theorem support28 : Certified choose → ∀ k, 20+k ≤ 28 → Row 28 k := by
  have ok : bandCheck choose 28 0 tests28 := by decide +kernel
  have sz : tests28.length = 9 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support28

private def tests29 : List (List ℕ) := [[3], [3], [3], [3], [33], [50, 30], [3, 30], [3, 30], [16, 30, 50, 12], [16, 43, 50, 19]]
theorem support29 : Certified choose → ∀ k, 20+k ≤ 29 → Row 29 k := by
  have ok : bandCheck choose 29 0 tests29 := by decide +kernel
  have sz : tests29.length = 10 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support29

private def tests30 : List (List ℕ) := [[3], [3], [3], [3], [33], [33, 30], [50, 30], [3, 30], [3, 30, 12], [16, 43, 50, 19], [16, 43, 50, 3, 12, 19]]
theorem support30 : Certified choose → ∀ k, 20+k ≤ 30 → Row 30 k := by
  have ok : bandCheck choose 30 0 tests30 := by decide +kernel
  have sz : tests30.length = 11 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support30

private def tests31 : List (List ℕ) := [[3], [3], [3], [3], [3], [33, 30], [50, 30], [3, 30], [3, 43, 30], [3, 43, 50], [16, 71, 50, 19], [16, 43, 50, 71, 19]]
theorem support31 : Certified choose → ∀ k, 20+k ≤ 31 → Row 31 k := by
  have ok : bandCheck choose 31 0 tests31 := by decide +kernel
  have sz : tests31.length = 12 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support31

private def tests32 : List (List ℕ) := [[3], [3], [3], [3], [3], [33, 30], [50, 30], [50, 30], [3, 30], [3, 43, 50], [3, 43, 19], [3, 43, 19, 71], [16, 71, 50, 19]]
theorem support32 : Certified choose → ∀ k, 20+k ≤ 32 → Row 32 k := by
  have ok : bandCheck choose 32 0 tests32 := by decide +kernel
  have sz : tests32.length = 13 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support32

private def tests33 : List (List ℕ) := [[3], [3], [3], [3], [3], [33, 30], [33, 30], [50, 30], [50, 30], [3, 43, 50], [3, 43, 50], [3, 43, 19, 71], [3, 71, 89], [16, 71, 50, 19, 12]]
theorem support33 : Certified choose → ∀ k, 20+k ≤ 33 → Row 33 k := by
  have ok : bandCheck choose 33 0 tests33 := by decide +kernel
  have sz : tests33.length = 14 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support33

private def tests34 : List (List ℕ) := [[3], [3], [3], [3], [3], [33], [33, 12], [50, 12], [50, 30], [50, 43], [3, 43, 50], [3, 43, 50, 12], [3, 43, 19, 12], [3, 43, 19, 12, 16, 50], [16, 85, 89, 50]]
theorem support34 : Certified choose → ∀ k, 20+k ≤ 34 → Row 34 k := by
  have ok : bandCheck choose 34 0 tests34 := by decide +kernel
  have sz : tests34.length = 15 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support34

private def tests35 : List (List ℕ) := [[3], [3], [3], [3], [3], [33], [33, 12], [50, 12], [50, 30], [50, 30], [50, 43], [3, 43, 50], [3, 43, 12, 50], [3, 89, 85], [16, 85, 89, 50], [16, 85, 50, 89]]
theorem support35 : Certified choose → ∀ k, 20+k ≤ 35 → Row 35 k := by
  have ok : bandCheck choose 35 0 tests35 := by decide +kernel
  have sz : tests35.length = 16 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support35


end Erdos151.Cap21.Reach
