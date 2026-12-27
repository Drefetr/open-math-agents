import Tables178
import PairSelector178

namespace Erdos151.Cap21.Paired
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests52 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [45, 4, 6], [45, 4, 6], [45, 4, 6], [45, 4, 6], [45, 4, 6], [45, 4, 6], [45, 4, 6, 13], [45, 4, 6, 13], [8, 4, 24, 45, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 6, 13]]
theorem support52 : Certified choose → ∀ k, 20+k ≤ 52 → Row 52 k := by
  have ok : bandCheck choose 52 0 tests52 := by decide +kernel
  have sz : tests52.length = 33 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support52

private def tests53 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4, 45], [45, 4, 6], [45, 4, 6], [45, 4, 6], [45, 4, 6, 13], [45, 4, 6], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13, 24], [45, 4, 6, 13, 24], [45, 4, 24, 13, 6], [45, 4, 24, 13, 6], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 24, 13], [8, 4, 6, 13]]
theorem support53 : Certified choose → ∀ k, 20+k ≤ 53 → Row 53 k := by
  have ok : bandCheck choose 53 0 tests53 := by decide +kernel
  have sz : tests53.length = 34 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support53

private def tests54 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [45, 4, 6], [45, 4, 6], [45, 4, 6], [45, 4, 6, 13], [45, 24, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13, 24], [45, 4, 6, 13, 24], [45, 4, 24, 13, 6], [45, 4, 24, 13, 6], [8, 4, 24, 13, 45], [8, 4, 6, 13], [8, 4, 6, 13]]
theorem support54 : Certified choose → ∀ k, 20+k ≤ 54 → Row 54 k := by
  have ok : bandCheck choose 54 0 tests54 := by decide +kernel
  have sz : tests54.length = 35 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support54

private def tests55 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4, 45], [45, 4, 6], [45, 4, 6], [45, 4, 6, 13], [45, 24, 4, 6, 13], [45, 24, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13, 24], [45, 4, 6, 13, 24], [45, 4, 6, 13, 24], [45, 4, 6, 13, 24], [45, 4, 6, 13, 24], [45, 4, 6, 13], [8, 4, 6, 13]]
theorem support55 : Certified choose → ∀ k, 20+k ≤ 55 → Row 55 k := by
  have ok : bandCheck choose 55 0 tests55 := by decide +kernel
  have sz : tests55.length = 36 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support55

private def tests56 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4, 45], [45, 4, 6], [45, 4, 6], [45, 24, 13], [45, 24, 4, 6, 13], [45, 24, 4, 6, 13], [45, 4, 6, 24, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13, 24], [45, 4, 6, 13, 24], [45, 4, 6, 13, 24], [45, 4, 6, 13, 24], [45, 4, 6, 13, 24], [45, 4, 6, 13], [45, 4, 6, 13]]
theorem support56 : Certified choose → ∀ k, 20+k ≤ 56 → Row 56 k := by
  have ok : bandCheck choose 56 0 tests56 := by decide +kernel
  have sz : tests56.length = 37 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support56

private def tests57 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4, 45], [45, 4, 6], [45, 24, 13], [45, 24, 4, 13], [45, 24, 4, 6, 13], [45, 4, 6, 24, 13], [45, 4, 6, 24, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 24, 13], [45, 4, 19, 13], [45, 4, 6, 13, 24], [45, 4, 6, 13, 24], [45, 4, 6, 13, 24], [45, 4, 6, 13, 19], [45, 4, 6, 13], [45, 4, 6, 13]]
theorem support57 : Certified choose → ∀ k, 20+k ≤ 57 → Row 57 k := by
  have ok : bandCheck choose 57 0 tests57 := by decide +kernel
  have sz : tests57.length = 38 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support57

private def tests58 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4, 45], [6, 4, 45], [45, 4, 6], [45, 24, 13], [45, 24, 4, 13], [45, 4, 24, 6, 13], [45, 4, 55, 13, 24], [45, 4, 6, 24, 13], [45, 4, 6, 24, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 6, 13], [45, 4, 6, 13]]
theorem support58 : Certified choose → ∀ k, 20+k ≤ 58 → Row 58 k := by
  have ok : bandCheck choose 58 0 tests58 := by decide +kernel
  have sz : tests58.length = 39 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support58

private def tests59 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [6], [6], [6], [6], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4], [6, 4, 45], [45, 4, 6], [45, 24, 4, 13], [45, 24, 4, 13], [45, 4, 55, 13], [45, 4, 55, 13, 24], [45, 4, 55, 13, 24], [45, 4, 55, 13, 24], [45, 4, 55, 13, 24], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 6, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 19, 13], [45, 4, 6, 13], [45, 4, 6, 13]]
theorem support59 : Certified choose → ∀ k, 20+k ≤ 59 → Row 59 k := by
  have ok : bandCheck choose 59 0 tests59 := by decide +kernel
  have sz : tests59.length = 40 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support59


end Erdos151.Cap21.Paired
