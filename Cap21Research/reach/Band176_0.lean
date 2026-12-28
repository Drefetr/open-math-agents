import Tables176
import ReachSelector176

namespace Erdos151.Cap21.Reach
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests20 : List (List ℕ) := [[3]]
theorem support20 : Certified choose → ∀ k, 20+k ≤ 20 → Row 20 k := by
  have ok : bandCheck choose 20 0 tests20 := by decide +kernel
  have sz : tests20.length = 1 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support20

private def tests21 : List (List ℕ) := [[3], [3]]
theorem support21 : Certified choose → ∀ k, 20+k ≤ 21 → Row 21 k := by
  have ok : bandCheck choose 21 0 tests21 := by decide +kernel
  have sz : tests21.length = 2 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support21

private def tests22 : List (List ℕ) := [[3], [3], [3]]
theorem support22 : Certified choose → ∀ k, 20+k ≤ 22 → Row 22 k := by
  have ok : bandCheck choose 22 0 tests22 := by decide +kernel
  have sz : tests22.length = 3 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support22

private def tests23 : List (List ℕ) := [[3], [3], [3], [3, 12]]
theorem support23 : Certified choose → ∀ k, 20+k ≤ 23 → Row 23 k := by
  have ok : bandCheck choose 23 0 tests23 := by decide +kernel
  have sz : tests23.length = 4 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support23

private def tests24 : List (List ℕ) := [[3], [3], [3], [50, 12], [3, 12]]
theorem support24 : Certified choose → ∀ k, 20+k ≤ 24 → Row 24 k := by
  have ok : bandCheck choose 24 0 tests24 := by decide +kernel
  have sz : tests24.length = 5 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support24

private def tests25 : List (List ℕ) := [[3], [3], [3], [33], [50, 12, 3], [16, 30]]
theorem support25 : Certified choose → ∀ k, 20+k ≤ 25 → Row 25 k := by
  have ok : bandCheck choose 25 0 tests25 := by decide +kernel
  have sz : tests25.length = 6 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support25

private def tests26 : List (List ℕ) := [[3], [3], [3], [33], [50, 12], [3, 30], [16, 89, 12]]
theorem support26 : Certified choose → ∀ k, 20+k ≤ 26 → Row 26 k := by
  have ok : bandCheck choose 26 0 tests26 := by decide +kernel
  have sz : tests26.length = 7 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support26

private def tests27 : List (List ℕ) := [[3], [3], [3], [3], [33, 12], [3, 30], [3, 30, 16], [16, 30, 3, 76, 12, 50]]
theorem support27 : Certified choose → ∀ k, 20+k ≤ 27 → Row 27 k := by
  have ok : bandCheck choose 27 0 tests27 := by decide +kernel
  have sz : tests27.length = 8 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support27


end Erdos151.Cap21.Reach
