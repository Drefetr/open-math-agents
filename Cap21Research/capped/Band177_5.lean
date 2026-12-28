import Tables177
import CappedSelector177

namespace Erdos151.Cap21.Capped
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests60 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8], [90], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6, 3, 13], [3, 6, 8, 13], [3, 6, 8, 13], [3, 14, 13, 6, 8], [3, 14, 13, 6, 8], [3, 14, 6, 13, 8], [3, 8, 13, 86, 6], [3, 8, 13, 86, 6], [3, 8, 13, 86, 31], [3, 8, 13, 31, 41, 23], [39, 41, 17, 23], [39, 41, 17, 23], [39, 17, 41], [3, 41, 17], [3, 41, 17], [3, 41, 17], [3, 41, 17], [3, 17, 41], [3, 17, 8], [10, 17, 8], [39, 17, 8]]
theorem support60 : Certified choose → ∀ k, 20+k ≤ 60 → Row 60 k := by
  have ok : bandCheck choose 60 0 tests60 := by decide +kernel
  have sz : tests60.length = 41 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support60

private def tests61 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8], [90], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6, 13], [3, 6, 8, 13], [3, 6, 8, 13], [3, 14, 76, 6, 8], [3, 14, 6, 13, 8], [3, 14, 6, 13, 8], [39, 14, 13, 36, 6, 8], [39, 8, 13, 36, 6, 14], [39, 8, 13, 86, 31], [39, 8, 31, 13, 41, 23], [39, 41, 31, 13, 23], [39, 41, 17, 23], [39, 41, 17, 23], [39, 41, 17, 23], [39, 41, 17, 23], [39, 41, 17, 3, 23], [39, 17, 41], [39, 17, 41], [39, 17, 41], [39, 17, 8], [39, 99], [99, 3]]
theorem support61 : Certified choose → ∀ k, 20+k ≤ 61 → Row 61 k := by
  have ok : bandCheck choose 61 0 tests61 := by decide +kernel
  have sz : tests61.length = 42 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support61

private def tests62 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8], [90], [90], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6, 13], [90, 6, 13], [39, 6, 8, 13], [39, 14, 76, 6], [39, 14, 6, 13], [39, 14, 6, 13], [39, 14, 13, 36, 6, 8], [39, 8, 13, 36, 6, 14], [39, 8, 13, 36, 14, 31], [39, 8, 31, 13, 23, 14], [39, 41, 31, 13, 23], [39, 41, 31, 17, 23], [39, 23, 17, 41], [39, 41, 17, 23], [39, 41, 17, 23], [39, 41, 17, 23], [39, 41, 17, 23], [39, 41, 17, 23], [39, 17, 41], [39, 99, 41], [39, 99], [99, 3], [99, 3]]
theorem support62 : Certified choose → ∀ k, 20+k ≤ 62 → Row 62 k := by
  have ok : bandCheck choose 62 0 tests62 := by decide +kernel
  have sz : tests62.length = 43 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support62

private def tests63 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8], [90], [90], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6, 13], [90, 76, 6], [90, 6, 13], [90, 6, 13, 14], [90, 6, 13, 14, 3], [39, 14, 76, 6], [39, 14, 13, 6, 36], [39, 14, 13, 6, 8, 36], [39, 86, 8, 13, 31], [39, 105, 31, 13, 8, 36], [39, 105, 31, 13, 8, 23], [39, 41, 31, 27, 23], [39, 41, 31, 27, 23], [39, 23, 27, 41, 31], [39, 41, 96, 17], [39, 41, 96, 17], [39, 41, 96, 17], [39, 41, 17, 96], [39, 41, 17, 23], [39, 41, 99], [39, 99, 8], [39, 99], [99, 3], [99], [99]]
theorem support63 : Certified choose → ∀ k, 20+k ≤ 63 → Row 63 k := by
  have ok : bandCheck choose 63 0 tests63 := by decide +kernel
  have sz : tests63.length = 44 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support63

private def tests64 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8], [90], [90], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6, 13], [90, 76, 6], [90, 76, 14], [90, 6, 13, 14], [90, 6, 13, 14], [90, 76, 36, 3], [90, 36, 13, 3, 6], [90, 36, 13, 31], [39, 86, 8, 13, 31], [39, 105, 31, 13, 8, 36], [39, 105, 31, 27, 8, 23], [39, 41, 27, 23, 31], [39, 41, 27, 23, 31], [39, 23, 27, 41, 31], [39, 41, 27, 23, 31], [39, 41, 96, 27], [39, 41, 96, 27], [39, 41, 96, 27], [39, 41, 96, 17], [39, 41, 99], [39, 99, 8], [39, 99], [99, 3], [99], [99], [99]]
theorem support64 : Certified choose → ∀ k, 20+k ≤ 64 → Row 64 k := by
  have ok : bandCheck choose 64 0 tests64 := by decide +kernel
  have sz : tests64.length = 45 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support64

private def tests65 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [18], [18], [90], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6, 13], [90, 76, 6], [90, 76, 14], [90, 6, 13, 14], [90, 76, 36], [90, 36, 76], [90, 36, 13, 6], [90, 36, 13, 31], [39, 86, 8, 13, 31], [39, 105, 31, 13, 8, 36], [39, 105, 31, 27, 8, 23], [39, 41, 27, 23, 31], [39, 23, 27, 8, 31], [39, 23, 27, 41, 31], [39, 41, 27, 23, 31], [39, 41, 96, 27], [39, 41, 27, 96, 23], [39, 41, 82, 47], [39, 41, 99], [39, 99, 41], [39, 99], [39, 99], [99, 3], [99], [99], [99], [99]]
theorem support65 : Certified choose → ∀ k, 20+k ≤ 65 → Row 65 k := by
  have ok : bandCheck choose 65 0 tests65 := by decide +kernel
  have sz : tests65.length = 46 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support65

private def tests66 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [18], [18], [18], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 24], [90, 24, 6], [90, 76, 14], [90, 76, 14], [90, 76, 36], [90, 36, 76], [90, 36, 76], [90, 36, 76], [90, 36, 13, 31], [90, 86, 13, 31, 3], [39, 105, 31, 27, 36, 8], [39, 105, 31, 27, 8, 23], [39, 41, 27, 23, 31], [39, 23, 27, 41, 31], [39, 23, 27, 41, 31], [11, 23, 27, 41, 3, 31], [39, 41, 27, 96, 23], [39, 41, 27, 96, 23], [39, 41, 82, 47], [39, 41, 82], [39, 99, 41], [39, 99], [33, 39, 99], [99, 3], [99], [99], [99], [99], [99]]
theorem support66 : Certified choose → ∀ k, 20+k ≤ 66 → Row 66 k := by
  have ok : bandCheck choose 66 0 tests66 := by decide +kernel
  have sz : tests66.length = 47 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support66

private def tests67 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [18], [18], [18], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 24], [90, 24, 6], [90, 76, 14], [90, 76, 14], [90, 76, 36], [90, 76, 36], [90, 36, 76], [90, 36, 76], [90, 36, 13, 31], [90, 86, 31, 50], [39, 105, 31, 27, 36, 8], [11, 105, 31, 27, 3, 23], [11, 23, 50, 41, 3, 31], [11, 23, 27, 31], [11, 23, 27, 31], [11, 23, 27, 41, 31], [11, 41, 27, 96, 23], [39, 41, 27, 96, 23], [39, 41, 82, 47], [39, 41, 82], [39, 99, 41], [11, 99, 39], [33, 99, 39], [99, 3], [99], [99], [99], [99], [99], [82]]
theorem support67 : Certified choose → ∀ k, 20+k ≤ 67 → Row 67 k := by
  have ok : bandCheck choose 67 0 tests67 := by decide +kernel
  have sz : tests67.length = 48 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support67


end Erdos151.Cap21.Capped
