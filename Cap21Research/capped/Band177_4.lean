import Tables177
import CappedSelector177

namespace Erdos151.Cap21.Capped
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests52 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8, 6], [8, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 59], [61, 59, 8], [61, 59, 8, 13], [61, 59, 13, 8], [61, 13, 14, 59], [61, 13, 14, 6], [61, 45, 13, 14], [61, 45, 13, 8], [61, 45, 13, 8, 25], [61, 45, 13, 8, 25], [61, 45, 13, 25], [61, 45, 17], [61, 45, 17], [61, 45, 17]]
theorem support52 : Certified choose → ∀ k, 20+k ≤ 52 → Row 52 k := by
  have ok : bandCheck choose 52 0 tests52 := by decide +kernel
  have sz : tests52.length = 33 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support52

private def tests53 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8], [8, 6], [8, 6], [90, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 59], [61, 59, 8, 13], [61, 59, 13, 8], [61, 59, 13, 8], [61, 13, 14, 59], [61, 6, 14, 13], [61, 13, 14, 25, 92], [61, 13, 92, 25], [61, 25, 92, 13], [61, 25, 92, 13], [61, 25, 92, 13], [61, 25, 92, 13], [61, 17, 92, 25], [61, 17, 92], [61, 17, 92]]
theorem support53 : Certified choose → ∀ k, 20+k ≤ 53 → Row 53 k := by
  have ok : bandCheck choose 53 0 tests53 := by decide +kernel
  have sz : tests53.length = 34 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support53

private def tests54 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8], [8, 6], [90, 6], [90, 6], [61, 6], [90, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6], [61, 6, 13], [61, 59, 8, 13], [61, 59, 13, 8], [61, 6, 13, 107], [61, 13, 14, 59], [61, 6, 14, 13], [61, 13, 14, 25], [61, 13, 92, 25], [61, 25, 92, 13], [61, 25, 92, 13], [61, 25, 92, 13], [61, 25, 92, 13], [61, 25, 92, 13], [61, 17, 92], [61, 17, 92], [61, 17, 92]]
theorem support54 : Certified choose → ∀ k, 20+k ≤ 54 → Row 54 k := by
  have ok : bandCheck choose 54 0 tests54 := by decide +kernel
  have sz : tests54.length = 35 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support54

private def tests55 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [61, 6], [90, 6], [61, 6], [61, 6], [61, 6], [61, 59, 8, 13], [61, 59, 13, 8], [61, 6, 13, 8], [61, 13, 14, 6], [61, 6, 14, 13], [61, 13, 14, 6], [61, 13, 14, 25], [3, 8, 25, 13, 14], [10, 92, 25, 13], [10, 92, 25, 13], [10, 92, 17, 25], [61, 17, 92, 3, 25], [61, 17, 92, 3], [61, 17, 92, 3], [61, 17, 92, 3], [61, 17, 92]]
theorem support55 : Certified choose → ∀ k, 20+k ≤ 55 → Row 55 k := by
  have ok : bandCheck choose 55 0 tests55 := by decide +kernel
  have sz : tests55.length = 36 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support55

private def tests56 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [61, 6], [90, 6], [90, 6], [61, 6], [61, 6], [61, 6, 8, 13], [61, 6, 13, 8], [61, 6, 8, 13], [61, 6, 14, 13], [3, 14, 13, 6, 61], [3, 14, 13, 6, 8], [3, 8, 13, 25, 14], [3, 8, 25, 13, 14], [10, 8, 25, 13, 14], [10, 25, 8, 13, 14], [10, 8, 25, 13, 14], [10, 25, 8, 13, 92], [10, 41, 17], [10, 17, 92, 8], [10, 17, 92], [10, 17, 92], [10, 17, 41]]
theorem support56 : Certified choose → ∀ k, 20+k ≤ 56 → Row 56 k := by
  have ok : bandCheck choose 56 0 tests56 := by decide +kernel
  have sz : tests56.length = 37 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support56

private def tests57 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8], [90], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [61, 6], [61, 6, 8, 13], [61, 6, 8, 13], [10, 6, 8, 13], [10, 14, 13, 6], [3, 14, 13, 6, 10], [3, 14, 13, 6, 8], [3, 8, 13, 14, 86], [3, 8, 25, 13, 14], [3, 8, 25, 13, 14], [10, 8, 25, 13, 14], [10, 8, 17, 41, 25], [10, 41, 17, 8, 25], [10, 41, 17], [10, 41, 17], [10, 17, 41], [10, 17, 41], [10, 17, 41], [10, 17, 8]]
theorem support57 : Certified choose → ∀ k, 20+k ≤ 57 → Row 57 k := by
  have ok : bandCheck choose 57 0 tests57 := by decide +kernel
  have sz : tests57.length = 38 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support57

private def tests58 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8], [90], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [61, 6], [61, 6, 90, 13], [10, 6, 8, 13], [10, 6, 8, 13], [10, 14, 13, 6, 3], [3, 14, 13, 6, 10], [3, 14, 13, 6, 8], [3, 8, 13, 86], [3, 8, 13, 86, 6], [3, 8, 13, 25, 86, 14], [3, 8, 17, 41, 25, 23], [3, 8, 17, 41, 23], [3, 41, 17, 8, 23], [3, 41, 17], [3, 41, 17], [3, 41, 17], [10, 17, 41], [10, 17, 41], [10, 17, 8], [10, 17, 8]]
theorem support58 : Certified choose → ∀ k, 20+k ≤ 58 → Row 58 k := by
  have ok : bandCheck choose 58 0 tests58 := by decide +kernel
  have sz : tests58.length = 39 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support58

private def tests59 : List (List ℕ) := [[3], [3], [3], [3], [3], [3], [3], [3], [8], [90], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [90, 6], [3, 6, 8, 13], [3, 6, 8, 13], [3, 6, 8, 13], [3, 14, 13, 6, 8], [3, 14, 13, 8, 6], [3, 14, 13, 8, 6], [3, 8, 13, 86], [3, 8, 13, 86, 6], [3, 8, 13, 86, 31, 14], [3, 8, 17, 41, 23, 31], [3, 8, 17, 41, 23], [39, 41, 17, 3, 23], [3, 41, 17], [3, 41, 17], [3, 41, 17], [3, 41, 17], [3, 41, 17], [3, 17, 41], [10, 17, 8], [10, 17, 8]]
theorem support59 : Certified choose → ∀ k, 20+k ≤ 59 → Row 59 k := by
  have ok : bandCheck choose 59 0 tests59 := by decide +kernel
  have sz : tests59.length = 40 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support59


end Erdos151.Cap21.Capped
