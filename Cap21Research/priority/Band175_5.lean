import Tables175
import PrioritySelector175

namespace Erdos151.Cap21.Priority
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests60 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [38], [38], [38], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [2, 6, 10], [2, 10, 6], [2, 31, 6, 10], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 36, 10, 6], [2, 36, 10, 6], [2, 31, 6], [2, 36, 6, 10], [2, 36, 6, 10], [38, 6, 10], [38, 27]]
theorem support60 : Certified choose → ∀ k, 20+k ≤ 60 → Row 60 k := by
  have ok : bandCheck choose 60 0 tests60 := by decide +kernel
  have sz : tests60.length = 41 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support60

private def tests61 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [38], [38], [38], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [2, 6, 10], [2, 10, 6], [2, 31, 6, 10], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 10, 31], [2, 36, 10, 6], [2, 36, 10, 6], [2, 31, 6], [2, 36, 6, 10], [2, 36, 6, 10], [38, 6, 10], [38, 27], [38, 27]]
theorem support61 : Certified choose → ∀ k, 20+k ≤ 61 → Row 61 k := by
  have ok : bandCheck choose 61 0 tests61 := by decide +kernel
  have sz : tests61.length = 42 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support61

private def tests62 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [38], [38], [38], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6, 10], [2, 31, 6], [2, 31, 6, 10], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 10, 31, 38], [2, 6, 10, 31, 38], [2, 6, 10, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 36, 10, 6], [2, 36, 10, 6], [2, 36, 6, 10], [2, 36, 6, 10], [2, 36, 6, 10], [38, 27, 10], [38, 27, 10], [38, 27], [38, 27]]
theorem support62 : Certified choose → ∀ k, 20+k ≤ 62 → Row 62 k := by
  have ok : bandCheck choose 62 0 tests62 := by decide +kernel
  have sz : tests62.length = 43 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support62

private def tests63 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [2], [38], [38], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6, 10], [2, 31, 6], [2, 31, 6, 10], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 36, 38, 6], [2, 36, 38, 6], [2, 36, 38, 6], [2, 36, 6, 10], [2, 36, 6, 10], [33, 36, 6], [33, 27, 10], [38, 27, 10], [38, 27], [38, 27], [36, 6]]
theorem support63 : Certified choose → ∀ k, 20+k ≤ 63 → Row 63 k := by
  have ok : bandCheck choose 63 0 tests63 := by decide +kernel
  have sz : tests63.length = 44 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support63

private def tests64 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [2], [38], [38], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6, 10], [38, 6, 10], [2, 31, 6], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 6, 31, 38], [2, 36, 38, 6], [2, 36, 6, 38], [2, 36, 6, 10], [33, 36, 6], [33, 36, 6], [33, 36, 6], [38, 27, 10], [38, 27, 10], [38, 27], [36, 6], [36]]
theorem support64 : Certified choose → ∀ k, 20+k ≤ 64 → Row 64 k := by
  have ok : bandCheck choose 64 0 tests64 := by decide +kernel
  have sz : tests64.length = 45 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support64

private def tests65 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [2], [38], [38], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6, 10], [38, 6, 10], [2, 31, 6], [2, 6, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 16, 6], [2, 6, 16, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 36, 38, 6], [2, 36, 6, 38], [33, 36, 2, 6], [33, 36, 6], [33, 36, 6], [33, 36, 6], [38, 36, 6], [38, 27, 10], [38, 27, 10], [36, 6, 2], [36], [36]]
theorem support65 : Certified choose → ∀ k, 20+k ≤ 65 → Row 65 k := by
  have ok : bandCheck choose 65 0 tests65 := by decide +kernel
  have sz : tests65.length = 46 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support65

private def tests66 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [2], [38], [38], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6, 10], [38, 6, 31], [2, 6, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 16, 6], [2, 6, 16, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 16, 27, 38, 21], [2, 16, 27, 38, 21], [2, 36, 38, 27], [2, 36, 38, 27], [2, 36, 38, 27], [33, 36, 6], [33, 36, 6], [33, 36, 6], [33, 36, 6], [38, 36, 6], [38, 27, 10], [38, 27, 10], [16, 6], [36], [36], [36]]
theorem support66 : Certified choose → ∀ k, 20+k ≤ 66 → Row 66 k := by
  have ok : bandCheck choose 66 0 tests66 := by decide +kernel
  have sz : tests66.length = 47 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support66

private def tests67 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [2], [38], [38], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6, 10], [38, 6, 31], [2, 6, 31], [2, 6, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31, 38], [2, 6, 31, 38], [2, 6, 16, 38], [2, 6, 16, 38], [2, 16, 6], [2, 16, 6], [2, 16, 6], [2, 16, 27, 38, 21], [2, 16, 27, 38, 21], [2, 16, 27, 21, 38], [2, 16, 27, 21, 38], [2, 36, 38, 27], [2, 36, 38, 27], [2, 36, 38, 27], [33, 36, 27], [33, 36, 27], [33, 36, 27], [33, 36, 6], [33, 36, 6], [38, 36, 27], [38, 27, 10], [16, 6], [36], [36], [36], [36]]
theorem support67 : Certified choose → ∀ k, 20+k ≤ 67 → Row 67 k := by
  have ok : bandCheck choose 67 0 tests67 := by decide +kernel
  have sz : tests67.length = 48 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support67


end Erdos151.Cap21.Priority
