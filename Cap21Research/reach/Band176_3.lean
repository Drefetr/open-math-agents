import Tables176
import ReachSelector176

namespace Erdos151.Cap21.Reach
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests44 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [19], [33, 12], [33, 12], [33, 12], [50, 43], [50, 43], [50, 43], [50, 43, 12], [50, 43, 12], [50, 43, 12, 19], [50, 43, 12, 19], [50, 43, 12, 19], [50, 43, 12, 19], [3, 19, 43, 85], [3, 19, 43, 85, 89], [3, 19, 43, 85, 50, 89], [3, 43, 19, 12, 50, 85, 89], [3, 72, 12, 30, 85, 33, 43, 68], [16, 72, 49, 12, 68, 85, 3]]
theorem support44 : Certified choose → ∀ k, 20+k ≤ 44 → Row 44 k := by
  have ok : bandCheck choose 44 0 tests44 := by decide +kernel
  have sz : tests44.length = 25 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support44

private def tests45 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [19], [33, 12], [33, 12], [33, 12], [50, 43], [50, 43], [50, 43], [50, 43], [50, 43, 12], [50, 43, 12, 19], [50, 43, 12, 19], [50, 43, 12, 19], [50, 43, 12, 19], [3, 43, 19, 85], [3, 19, 43, 85, 89], [3, 19, 43, 12, 50, 85, 89], [3, 19, 43, 12, 85, 50, 89], [3, 33, 12, 30, 85, 19, 43, 54], [16, 33, 12, 30, 19, 49, 3, 85, 54], [16, 72, 49, 12, 3, 54, 23]]
theorem support45 : Certified choose → ∀ k, 20+k ≤ 45 → Row 45 k := by
  have ok : bandCheck choose 45 0 tests45 := by decide +kernel
  have sz : tests45.length = 26 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support45

private def tests46 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [19], [33, 12], [33, 12], [33, 12], [33, 43], [50, 43], [50, 43], [50, 43], [50, 43, 12], [50, 43, 12, 19], [50, 43, 12, 19], [50, 43, 12, 19], [50, 43, 12, 19], [3, 43, 19, 85], [3, 19, 43, 85, 12, 89], [3, 19, 43, 12, 50, 85, 89], [3, 19, 43, 12, 50, 85, 89], [3, 19, 12, 30, 33, 85, 43, 54], [3, 33, 12, 30, 19, 23, 54, 16, 71], [3, 33, 30, 12, 23, 19, 16, 49], [3, 72, 49, 12, 16, 23, 30]]
theorem support46 : Certified choose → ∀ k, 20+k ≤ 46 → Row 46 k := by
  have ok : bandCheck choose 46 0 tests46 := by decide +kernel
  have sz : tests46.length = 27 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support46

private def tests47 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [19], [33, 12], [33, 12], [33, 12], [33, 12], [50, 43], [50, 43], [50, 43], [50, 43, 12], [50, 71, 12, 19], [3, 43, 19, 12], [50, 43, 12, 19], [3, 43, 19, 12], [3, 43, 19, 12], [3, 19, 43, 12, 71, 89], [3, 19, 43, 12, 50, 89, 71], [3, 19, 43, 12, 16, 50, 89, 71], [16, 33, 71, 12, 54, 3, 19, 43], [16, 33, 54, 71, 12, 30], [16, 33, 71, 54, 12], [16, 33, 30, 12, 23, 54, 49], [16, 49, 33, 12, 23, 72]]
theorem support47 : Certified choose → ∀ k, 20+k ≤ 47 → Row 47 k := by
  have ok : bandCheck choose 47 0 tests47 := by decide +kernel
  have sz : tests47.length = 28 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support47

private def tests48 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [19], [33, 12], [33, 12], [33, 12], [33, 12], [33, 43, 3], [50, 43], [50, 43], [50, 43, 12], [50, 71, 19], [3, 43, 19, 12], [3, 43, 19, 12], [3, 43, 19, 12], [3, 43, 19, 12], [3, 19, 43, 12, 71], [3, 19, 43, 12, 50, 71, 89], [3, 19, 43, 12, 16, 50, 71, 89], [16, 33, 71, 54, 12, 43], [16, 33, 71, 54, 12], [16, 33, 71, 54, 12], [16, 33, 54, 71, 12, 23], [16, 33, 49, 12, 54, 23], [16, 49, 33, 12, 19, 23]]
theorem support48 : Certified choose → ∀ k, 20+k ≤ 48 → Row 48 k := by
  have ok : bandCheck choose 48 0 tests48 := by decide +kernel
  have sz : tests48.length = 29 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support48

private def tests49 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [19], [33, 12], [33, 12], [33, 12], [33, 12], [33, 43], [50, 43], [50, 43], [50, 43, 12], [50, 71, 12, 19], [50, 43, 12, 3, 19], [3, 43, 19, 12], [3, 43, 19, 12], [3, 43, 19, 12], [3, 19, 43, 12, 71], [3, 19, 43, 12, 50, 71, 89], [3, 19, 43, 12, 50, 71, 89, 16], [16, 33, 43, 12, 54, 71], [16, 33, 54, 71, 12, 30], [16, 33, 30, 12, 71, 19], [16, 33, 54, 23, 12, 30], [16, 33, 23, 54, 12, 30], [16, 33, 49, 12, 19, 23, 54], [3, 49, 72, 12, 23]]
theorem support49 : Certified choose → ∀ k, 20+k ≤ 49 → Row 49 k := by
  have ok : bandCheck choose 49 0 tests49 := by decide +kernel
  have sz : tests49.length = 30 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support49

private def tests50 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [19], [33, 12], [33, 12], [33, 12], [33, 12], [50, 43], [50, 43], [50, 43], [50, 43, 12], [50, 43, 12, 19], [50, 43, 12, 19], [3, 43, 19, 12], [3, 43, 19, 12], [3, 43, 19, 12], [3, 19, 43, 12], [3, 19, 43, 12, 50, 71, 89], [3, 19, 43, 12, 50, 71, 89, 16], [16, 33, 43, 12, 54, 23], [16, 33, 54, 12, 71, 23, 30], [16, 33, 54, 12, 71, 23, 30], [16, 33, 23, 54, 12, 30], [16, 33, 23, 30, 12, 54, 19], [16, 33, 23, 54, 12, 30, 19], [3, 49, 33, 12, 72, 23, 16], [3, 49, 33, 12, 23]]
theorem support50 : Certified choose → ∀ k, 20+k ≤ 50 → Row 50 k := by
  have ok : bandCheck choose 50 0 tests50 := by decide +kernel
  have sz : tests50.length = 31 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support50

private def tests51 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [33], [33, 12], [33, 12], [33, 12], [33, 12], [9, 43], [9, 43], [50, 43], [50, 43], [50, 43, 12, 19], [50, 43, 12, 19], [3, 43, 19, 12], [3, 43, 19, 12], [3, 43, 19, 12], [3, 19, 43, 12, 89], [3, 19, 43, 12, 50, 89, 71], [3, 19, 43, 12, 50, 89, 16, 23], [16, 33, 43, 12, 54, 23], [16, 33, 54, 12, 71, 23, 30], [16, 33, 23, 54, 12, 30], [16, 33, 23, 54, 12, 30], [16, 33, 23, 30, 12, 19, 54], [16, 33, 23, 30, 12, 19, 54], [3, 33, 49, 12, 54, 16, 23, 72], [3, 49, 33, 12, 23, 72], [3, 49, 9, 12, 23]]
theorem support51 : Certified choose → ∀ k, 20+k ≤ 51 → Row 51 k := by
  have ok : bandCheck choose 51 0 tests51 := by decide +kernel
  have sz : tests51.length = 32 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support51


end Erdos151.Cap21.Reach
