import Tables174
import DownSelector174

namespace Erdos151.Cap21.Down
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests44 : List (List ℕ) := [[11], [11], [5], [5], [5, 18], [5, 18], [43, 18], [5, 18], [43, 18], [43, 18], [5, 18], [5, 18, 43], [5, 18, 27], [5, 18, 80], [5, 18, 27], [5, 18, 27], [5, 18, 27], [5, 18, 80], [5, 90, 80, 51], [5, 90, 43, 51, 80], [62, 90, 76, 80, 82], [62, 90, 76, 61, 82], [62, 90, 64, 76], [62, 90, 64, 5], [62, 64, 90]]
theorem support44 : Certified choose → ∀ k, 20+k ≤ 44 → Row 44 k := by
  have ok : bandCheck choose 44 0 tests44 := by decide +kernel
  have sz : tests44.length = 25 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support44

private def tests45 : List (List ℕ) := [[11], [11], [5], [5], [5, 18], [5, 18], [43, 18], [5, 18], [43, 18], [43, 18], [5, 18], [43, 18], [5, 18, 27], [5, 18, 27], [5, 18, 80], [43, 18, 27], [5, 18, 27], [5, 18, 80], [5, 90, 80, 18], [5, 90, 80, 51], [62, 90, 80, 5, 82], [62, 90, 76, 82, 61], [62, 90, 76, 48], [62, 90, 61, 48], [62, 90, 64], [62, 64, 90]]
theorem support45 : Certified choose → ∀ k, 20+k ≤ 45 → Row 45 k := by
  have ok : bandCheck choose 45 0 tests45 := by decide +kernel
  have sz : tests45.length = 26 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support45

private def tests46 : List (List ℕ) := [[11], [11], [5], [5], [5, 18], [5, 18], [43, 18], [5, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18], [5, 18, 27], [5, 18, 27], [5, 18, 80], [43, 18, 27], [5, 18, 27], [5, 18, 27, 71], [5, 90, 80, 51], [62, 90, 80, 5, 51], [62, 90, 61, 5, 11, 48], [62, 90, 61, 11, 48], [62, 90, 61, 48], [62, 90, 48, 5], [62, 90, 48], [28, 90, 48]]
theorem support46 : Certified choose → ∀ k, 20+k ≤ 46 → Row 46 k := by
  have ok : bandCheck choose 46 0 tests46 := by decide +kernel
  have sz : tests46.length = 27 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support46

private def tests47 : List (List ℕ) := [[11], [11], [5], [5], [5, 18], [5, 18], [43, 18], [5, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18, 27], [5, 18, 27], [8, 18, 43, 27], [11, 5, 18, 27, 43], [43, 18, 27], [5, 18, 27, 71], [5, 90, 43, 27, 51], [8, 90, 43, 80, 48], [28, 90, 5, 61, 48], [28, 90, 61, 8, 48], [28, 90, 48, 5, 8], [28, 90, 61, 48], [28, 48, 90], [28, 48, 90], [28, 90, 48]]
theorem support47 : Certified choose → ∀ k, 20+k ≤ 47 → Row 47 k := by
  have ok : bandCheck choose 47 0 tests47 := by decide +kernel
  have sz : tests47.length = 28 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support47

private def tests48 : List (List ℕ) := [[11], [11], [5], [5], [95], [5, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18, 27], [5, 18, 27], [5, 18, 27], [8, 18, 43, 27], [8, 18, 43, 27], [43, 18, 27, 71], [5, 90, 61, 51], [8, 90, 43, 27, 48], [8, 90, 61, 48], [28, 61, 90, 8, 48, 7], [28, 90, 61, 8, 48], [8, 90, 48, 5], [8, 90, 48, 5], [28, 48, 90], [28, 90, 48], [59, 90, 48]]
theorem support48 : Certified choose → ∀ k, 20+k ≤ 48 → Row 48 k := by
  have ok : bandCheck choose 48 0 tests48 := by decide +kernel
  have sz : tests48.length = 29 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support48

private def tests49 : List (List ℕ) := [[11], [11], [5], [5], [95], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18, 27], [43, 18, 27], [5, 18, 27], [5, 18, 27, 11], [8, 18, 43, 27], [8, 7, 43, 51, 27], [5, 90, 92, 51], [8, 90, 92, 7, 84], [8, 90, 61, 48], [8, 7, 61, 48, 90], [8, 61, 7, 48, 90], [8, 61, 7, 48, 90], [8, 48, 7, 5, 90], [8, 48, 7, 90, 5], [28, 48, 7, 90], [5, 48, 7, 90], [30, 7, 48, 90]]
theorem support49 : Certified choose → ∀ k, 20+k ≤ 49 → Row 49 k := by
  have ok : bandCheck choose 49 0 tests49 := by decide +kernel
  have sz : tests49.length = 30 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support49

private def tests50 : List (List ℕ) := [[11], [11], [5], [5], [95], [95, 18], [43, 18], [5, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18, 27], [43, 18, 27], [43, 18, 27], [5, 18, 27], [8, 18, 92], [8, 7, 92, 51], [8, 7, 43, 92, 45, 84], [8, 7, 92, 84, 45], [8, 7, 61, 45, 84], [8, 7, 61, 45, 48], [8, 7, 61, 48, 45], [8, 7, 61, 48, 45], [8, 7, 61, 48, 45], [8, 7, 48, 5, 45], [8, 7, 48, 5, 45], [30, 7, 48, 45], [30, 7, 48, 45], [30, 7, 45, 48]]
theorem support50 : Certified choose → ∀ k, 20+k ≤ 50 → Row 50 k := by
  have ok : bandCheck choose 50 0 tests50 := by decide +kernel
  have sz : tests50.length = 31 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support50

private def tests51 : List (List ℕ) := [[11], [11], [5], [5], [95], [95, 18], [43, 18], [5, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18, 27], [43, 18, 27], [43, 18, 27], [43, 18, 27], [5, 18, 27], [8, 18, 92], [8, 92, 7, 51], [8, 7, 92, 45, 84], [8, 7, 92, 45, 84], [8, 7, 92, 45, 84], [8, 7, 92, 45, 48], [8, 7, 61, 45, 48], [8, 7, 61, 45, 48], [8, 7, 61, 45, 48], [8, 7, 61, 45, 48], [8, 7, 48, 5, 45], [30, 7, 45, 48], [30, 7, 45, 48], [30, 7, 45, 48], [30, 7, 53]]
theorem support51 : Certified choose → ∀ k, 20+k ≤ 51 → Row 51 k := by
  have ok : bandCheck choose 51 0 tests51 := by decide +kernel
  have sz : tests51.length = 32 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support51


end Erdos151.Cap21.Down
