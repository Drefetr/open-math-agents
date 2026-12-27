import Tables178
import PairSelector178

namespace Erdos151.Cap21.Paired
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests44 : List (List ℕ) := [[4], [1], [1], [6], [6], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4, 8], [8, 4], [8, 4], [8, 4], [8, 4], [8, 4], [8, 4], [8, 4], [8, 4, 24], [8, 4, 24, 13], [8, 4, 24, 53], [8, 4, 24, 53]]
theorem support44 : Certified choose → ∀ k, 20+k ≤ 44 → Row 44 k := by
  have ok : bandCheck choose 44 0 tests44 := by decide +kernel
  have sz : tests44.length = 25 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support44

private def tests45 : List (List ℕ) := [[4], [1], [1], [6], [6], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [8, 4, 6], [8, 4], [8, 4], [8, 4], [8, 4], [8, 4], [8, 4], [8, 4, 24], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 53], [8, 4, 24, 53]]
theorem support45 : Certified choose → ∀ k, 20+k ≤ 45 → Row 45 k := by
  have ok : bandCheck choose 45 0 tests45 := by decide +kernel
  have sz : tests45.length = 26 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support45

private def tests46 : List (List ℕ) := [[4], [1], [1], [1], [6], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [8, 4, 6], [8, 4], [8, 4], [8, 4], [8, 4], [8, 4], [8, 4, 24], [8, 4, 24, 13], [8, 4, 13, 24], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 53]]
theorem support46 : Certified choose → ∀ k, 20+k ≤ 46 → Row 46 k := by
  have ok : bandCheck choose 46 0 tests46 := by decide +kernel
  have sz : tests46.length = 27 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support46

private def tests47 : List (List ℕ) := [[4], [1], [1], [1], [6], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [8, 4, 6], [8, 4, 6], [8, 4], [8, 4], [8, 4], [8, 4], [8, 4, 24], [8, 4, 24, 13], [8, 4, 13, 24], [8, 4, 13, 24], [8, 4, 13, 24], [8, 4, 24, 13], [8, 4, 13, 24]]
theorem support47 : Certified choose → ∀ k, 20+k ≤ 47 → Row 47 k := by
  have ok : bandCheck choose 47 0 tests47 := by decide +kernel
  have sz : tests47.length = 28 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support47

private def tests48 : List (List ℕ) := [[4], [1], [1], [1], [6], [6], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4, 8], [8, 4, 6], [8, 4, 6], [8, 4], [8, 4], [8, 4], [8, 4, 6], [8, 4, 24], [8, 4, 24, 13], [8, 4, 13, 24], [8, 4, 13, 24], [8, 4, 13, 24], [8, 4, 13, 24], [8, 4, 13, 24]]
theorem support48 : Certified choose → ∀ k, 20+k ≤ 48 → Row 48 k := by
  have ok : bandCheck choose 48 0 tests48 := by decide +kernel
  have sz : tests48.length = 29 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support48

private def tests49 : List (List ℕ) := [[4], [1], [1], [1], [1], [6], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4, 8], [8, 4, 45, 6], [8, 4, 6, 45], [8, 4], [8, 4], [8, 4, 6], [8, 4, 6], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13, 6], [8, 4, 13, 24], [8, 4, 13]]
theorem support49 : Certified choose → ∀ k, 20+k ≤ 49 → Row 49 k := by
  have ok : bandCheck choose 49 0 tests49 := by decide +kernel
  have sz : tests49.length = 30 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support49

private def tests50 : List (List ℕ) := [[1], [1], [1], [1], [1], [6], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [45, 4, 6], [45, 4, 6], [45, 24, 4], [8, 4, 6], [8, 4, 6], [8, 4, 6], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 13, 24], [8, 4, 13]]
theorem support50 : Certified choose → ∀ k, 20+k ≤ 50 → Row 50 k := by
  have ok : bandCheck choose 50 0 tests50 := by decide +kernel
  have sz : tests50.length = 31 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support50

private def tests51 : List (List ℕ) := [[1], [1], [1], [1], [1], [6], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4, 45], [45, 4, 6], [45, 24, 4], [45, 4, 6], [45, 4, 6], [8, 4, 6, 45], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 13]]
theorem support51 : Certified choose → ∀ k, 20+k ≤ 51 → Row 51 k := by
  have ok : bandCheck choose 51 0 tests51 := by decide +kernel
  have sz : tests51.length = 32 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support51


end Erdos151.Cap21.Paired
