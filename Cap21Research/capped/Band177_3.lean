import Tables177
import CappedSelector177

namespace Erdos151.Cap21.Capped
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests44 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [107], [107, 3], [10, 6], [10, 6], [10, 6], [61, 6], [10, 6], [10, 6], [10, 6], [61, 59], [61, 59], [10, 59, 61], [10, 59, 107, 13], [10, 59, 107, 13], [10, 59, 107, 13], [10, 59, 107, 13, 30], [10, 30, 107, 13, 81, 77], [10, 30, 19, 13, 81, 68]]
theorem support44 : Certified choose → ∀ k, 20+k ≤ 44 → Row 44 k := by
  have ok : bandCheck choose 44 0 tests44 := by decide +kernel
  have sz : tests44.length = 25 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support44

private def tests45 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [107], [107, 3], [10, 6], [61, 6], [10, 6], [61, 6], [61, 6], [10, 6], [10, 6], [61, 6], [61, 59], [61, 59], [10, 59, 107, 13], [10, 59, 107, 13], [10, 59, 107, 13], [10, 59, 107, 13, 30], [10, 30, 13, 107, 59], [10, 30, 19, 13, 81], [10, 19, 81, 13, 30]]
theorem support45 : Certified choose → ∀ k, 20+k ≤ 45 → Row 45 k := by
  have ok : bandCheck choose 45 0 tests45 := by decide +kernel
  have sz : tests45.length = 26 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support45

private def tests46 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [107], [107, 3], [10, 6], [61, 6], [10, 6], [61, 6], [61, 6], [10, 6], [10, 6], [61, 6], [61, 59], [61, 59], [61, 59], [61, 59, 107, 13], [10, 59, 107, 13], [10, 59, 107, 13], [10, 30, 13, 107, 59], [10, 30, 13, 19, 59], [10, 19, 30, 13, 81], [10, 19, 30, 13, 81]]
theorem support46 : Certified choose → ∀ k, 20+k ≤ 46 → Row 46 k := by
  have ok : bandCheck choose 46 0 tests46 := by decide +kernel
  have sz : tests46.length = 27 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support46

private def tests47 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [8], [8, 6], [8, 6, 3], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 59], [61, 59], [61, 59, 13, 107], [61, 59, 13, 107], [10, 59, 107, 13], [10, 59, 19, 13, 77], [10, 19, 13, 30, 59, 77], [10, 19, 13, 30, 3, 77, 25], [10, 19, 13, 30, 3, 25, 77], [10, 92, 13, 25, 19, 30]]
theorem support47 : Certified choose → ∀ k, 20+k ≤ 47 → Row 47 k := by
  have ok : bandCheck choose 47 0 tests47 := by decide +kernel
  have sz : tests47.length = 28 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support47

private def tests48 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [8], [8, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 59], [61, 59], [61, 59, 13, 107], [61, 59, 13, 107], [61, 59, 13, 107], [61, 59, 19, 13, 14], [10, 19, 13, 30, 59, 77], [3, 19, 13, 45, 10, 77, 25], [3, 19, 45, 13, 25], [10, 92, 25, 13], [10, 92, 25, 13]]
theorem support48 : Certified choose → ∀ k, 20+k ≤ 48 → Row 48 k := by
  have ok : bandCheck choose 48 0 tests48 := by decide +kernel
  have sz : tests48.length = 29 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support48

private def tests49 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [8], [8, 6], [8, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 59], [61, 59], [61, 59, 8, 13], [61, 59, 13, 107], [61, 59, 13, 107], [61, 59, 14, 13, 107], [10, 19, 13, 45, 59, 14], [10, 19, 13, 45, 14, 25], [10, 19, 45, 13, 25], [10, 92, 25, 13], [10, 92, 25, 13], [10, 92, 25, 13]]
theorem support49 : Certified choose → ∀ k, 20+k ≤ 49 → Row 49 k := by
  have ok : bandCheck choose 49 0 tests49 := by decide +kernel
  have sz : tests49.length = 30 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support49

private def tests50 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8, 6], [8, 6], [8, 6, 3], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 59], [61, 59], [61, 59, 8, 13], [61, 59, 13, 8], [61, 59, 13, 107], [61, 59, 14, 13], [61, 13, 14, 45, 19], [10, 19, 45, 13, 6, 61], [10, 92, 25, 13, 61], [10, 92, 25, 13], [10, 92, 25, 13], [10, 92, 25, 13], [10, 45, 8, 13, 25]]
theorem support50 : Certified choose → ∀ k, 20+k ≤ 50 → Row 50 k := by
  have ok : bandCheck choose 50 0 tests50 := by decide +kernel
  have sz : tests50.length = 31 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support50

private def tests51 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8, 6], [8, 6], [8, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 59], [61, 59, 8, 13], [61, 59, 8, 13], [61, 59, 13, 8], [61, 13, 14, 59], [61, 13, 14, 45], [61, 13, 14, 45], [61, 45, 13, 8], [61, 45, 13, 3, 8, 25], [61, 45, 13, 25, 8], [61, 45, 13, 25], [61, 45, 13, 25], [61, 45, 17]]
theorem support51 : Certified choose → ∀ k, 20+k ≤ 51 → Row 51 k := by
  have ok : bandCheck choose 51 0 tests51 := by decide +kernel
  have sz : tests51.length = 32 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support51


end Erdos151.Cap21.Capped
