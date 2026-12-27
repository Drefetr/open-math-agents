import Tables178
import PairSelector178

namespace Erdos151.Cap21.Paired
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests60 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4, 45], [6, 4], [6, 4, 45], [45, 36, 13, 6], [45, 36, 13, 6], [45, 24, 4, 13], [45, 4, 55, 13], [45, 55, 4, 13], [45, 4, 55, 13, 24], [45, 4, 55, 13, 24], [45, 4, 55, 13, 24], [45, 4, 55, 13, 24], [45, 4, 55, 13, 24], [45, 4, 55, 13, 24], [45, 4, 55, 13, 24], [45, 4, 24, 6, 13], [45, 4, 19, 13, 24], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 6, 13], [45, 4, 6, 13]]
theorem support60 : Certified choose → ∀ k, 20+k ≤ 60 → Row 60 k := by
  have ok : bandCheck choose 60 0 tests60 := by decide +kernel
  have sz : tests60.length = 41 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support60

private def tests61 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4, 45], [6, 4, 45], [6, 4, 45], [45, 36, 13, 6], [45, 24, 4, 13], [45, 24, 4, 13], [45, 55, 13, 36], [45, 55, 13, 36], [45, 55, 13, 36], [45, 13, 55, 36], [45, 13, 55, 36], [45, 13, 55, 36], [45, 47, 55, 13, 6, 24], [45, 4, 55, 13, 24], [45, 4, 55, 13, 24], [45, 4, 55, 13, 24], [45, 4, 24, 6, 13], [45, 4, 19, 13, 24], [45, 4, 19, 13, 24], [45, 4, 19, 13, 24], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 6, 13]]
theorem support61 : Certified choose → ∀ k, 20+k ≤ 61 → Row 61 k := by
  have ok : bandCheck choose 61 0 tests61 := by decide +kernel
  have sz : tests61.length = 42 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support61

private def tests62 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 13, 45], [45, 36, 13, 6], [6, 4, 45, 13], [45, 36, 13, 6], [45, 36, 6, 13], [45, 55, 13, 36], [45, 55, 13, 36], [45, 55, 13, 36], [45, 13, 55, 36], [45, 13, 55, 36], [45, 13, 55, 36], [45, 47, 55, 13, 6, 24], [45, 19, 47, 13, 24, 36], [45, 4, 55, 13, 24], [45, 4, 55, 13, 24], [45, 44, 4, 13], [45, 44, 4, 13], [45, 44, 4, 13], [45, 44, 4, 13], [45, 44, 4, 13], [45, 4, 19, 13], [45, 4, 19, 13], [19, 58, 13, 4], [19, 4, 13]]
theorem support62 : Certified choose → ∀ k, 20+k ≤ 62 → Row 62 k := by
  have ok : bandCheck choose 62 0 tests62 := by decide +kernel
  have sz : tests62.length = 43 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support62

private def tests63 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 13, 45], [45, 36, 13, 6], [45, 36, 6, 13], [45, 36, 13, 6], [45, 36, 6, 13], [45, 55, 13, 36], [45, 55, 13, 36], [45, 55, 13, 36], [45, 55, 13, 36], [45, 13, 55, 36], [45, 13, 55, 36], [45, 55, 47, 13, 24], [45, 47, 19, 13, 24, 36], [45, 19, 4, 13, 24, 36], [45, 44, 47, 13], [45, 44, 47, 13], [45, 44, 4, 13, 36], [45, 44, 4, 13], [45, 44, 4, 13], [45, 44, 4, 13], [45, 44, 4, 13], [45, 7, 4, 13], [19, 58, 13], [19, 4, 13], [19, 4, 13]]
theorem support63 : Certified choose → ∀ k, 20+k ≤ 63 → Row 63 k := by
  have ok : bandCheck choose 63 0 tests63 := by decide +kernel
  have sz : tests63.length = 44 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support63

private def tests64 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 13], [6, 13, 45], [6, 47, 45, 13], [45, 36, 6, 13], [45, 36, 6, 13], [45, 36, 6, 13], [45, 55, 13, 36], [45, 55, 13, 36], [45, 55, 13, 36], [45, 55, 13, 36], [45, 13, 55, 36], [45, 13, 55, 36], [45, 47, 55, 13, 24], [45, 47, 19, 13, 24], [45, 19, 15, 13, 4], [45, 19, 13, 15, 4, 24], [45, 44, 47, 13], [45, 44, 4, 13, 36], [45, 44, 4, 13, 15], [45, 44, 4, 13, 15], [45, 44, 4, 13], [45, 7, 4, 13], [45, 58, 13, 6], [19, 25, 13], [19, 4, 13], [19, 4, 13], [44, 30, 4]]
theorem support64 : Certified choose → ∀ k, 20+k ≤ 64 → Row 64 k := by
  have ok : bandCheck choose 64 0 tests64 := by decide +kernel
  have sz : tests64.length = 45 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support64

private def tests65 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 13], [6, 47, 45], [6, 47, 45, 13], [45, 36, 6, 13], [45, 36, 6, 13], [45, 55, 13, 36], [45, 36, 6, 13], [45, 55, 13, 36], [45, 55, 13, 36], [45, 55, 13, 36], [45, 13, 55, 36], [45, 36, 6, 13], [45, 47, 55, 13, 36], [45, 47, 55, 13, 6, 15], [45, 15, 19, 13, 47], [45, 15, 19, 13, 47], [45, 44, 13, 47, 15], [45, 44, 4, 13, 36], [45, 44, 4, 13, 15], [45, 44, 25, 13], [45, 7, 25, 13], [45, 7, 4, 13], [45, 58, 13, 6], [19, 25, 13], [19, 25, 13], [19, 4, 13], [44, 30], [7, 30]]
theorem support65 : Certified choose → ∀ k, 20+k ≤ 65 → Row 65 k := by
  have ok : bandCheck choose 65 0 tests65 := by decide +kernel
  have sz : tests65.length = 46 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support65

private def tests66 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 13], [6, 47, 45], [6, 47, 45, 13], [45, 36, 6, 13], [45, 36, 6, 13], [45, 55, 13, 36], [45, 13, 55, 36], [45, 55, 13, 36], [45, 55, 13, 36], [45, 13, 55, 36], [45, 13, 55, 36], [45, 15, 13, 6, 36], [45, 15, 13, 6, 47], [45, 15, 6, 13, 47], [45, 15, 19, 13, 47], [45, 44, 13, 15, 47, 6], [45, 44, 13, 15, 47], [45, 44, 13, 15, 54], [45, 44, 54, 13, 15], [45, 44, 25, 13], [45, 7, 25, 13], [45, 58, 13, 6], [19, 25, 13, 45], [19, 25, 13], [19, 25, 13], [44, 54, 13], [44, 30], [7, 30], [58, 13]]
theorem support66 : Certified choose → ∀ k, 20+k ≤ 66 → Row 66 k := by
  have ok : bandCheck choose 66 0 tests66 := by decide +kernel
  have sz : tests66.length = 47 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support66

private def tests67 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 13], [6, 13], [6, 47, 1], [45, 36, 13], [45, 36, 6, 13], [45, 36, 6, 13], [45, 55, 13, 36], [45, 13, 55, 36], [45, 36, 6, 13], [45, 55, 13, 36], [45, 55, 13, 36], [45, 36, 6, 13], [45, 15, 13, 6, 36], [45, 15, 13, 6, 47], [45, 15, 30, 6, 36], [45, 44, 13, 15, 47, 6], [45, 44, 13, 15, 47], [45, 44, 13, 15, 47], [45, 44, 13, 15, 54], [45, 44, 54, 15, 30], [45, 7, 25, 13], [45, 7, 25, 13], [45, 58, 30, 6], [19, 25, 30, 45], [19, 25, 30], [19, 25, 30], [44, 54, 13], [44, 30], [7, 30], [58, 13], [25, 13]]
theorem support67 : Certified choose → ∀ k, 20+k ≤ 67 → Row 67 k := by
  have ok : bandCheck choose 67 0 tests67 := by decide +kernel
  have sz : tests67.length = 48 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support67


end Erdos151.Cap21.Paired
