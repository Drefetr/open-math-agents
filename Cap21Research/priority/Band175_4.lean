import Tables175
import PrioritySelector175

namespace Erdos151.Cap21.Priority
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests52 : List (List ℕ) := [[14], [14], [2], [2], [2], [38], [38], [38, 35], [38, 35], [38, 35], [4, 35], [4, 44], [4, 44, 20], [4, 44, 20, 6], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [41, 6, 10, 4], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10]]
theorem support52 : Certified choose → ∀ k, 20+k ≤ 52 → Row 52 k := by
  have ok : bandCheck choose 52 0 tests52 := by decide +kernel
  have sz : tests52.length = 33 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support52

private def tests53 : List (List ℕ) := [[14], [14], [2], [2], [2], [38], [38], [38, 35], [38, 35], [38, 35], [38, 6], [4, 44, 38], [4, 44, 20], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [41, 6, 10, 4], [41, 6, 10, 4], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10]]
theorem support53 : Certified choose → ∀ k, 20+k ≤ 53 → Row 53 k := by
  have ok : bandCheck choose 53 0 tests53 := by decide +kernel
  have sz : tests53.length = 34 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support53

private def tests54 : List (List ℕ) := [[14], [2], [2], [2], [2], [38], [38], [38, 35], [38, 35], [38, 35], [38, 6], [4, 31, 6], [4, 6, 38], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [41, 6, 10], [41, 6, 10], [41, 6, 10, 4], [41, 6, 10, 4], [41, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10]]
theorem support54 : Certified choose → ∀ k, 20+k ≤ 54 → Row 54 k := by
  have ok : bandCheck choose 54 0 tests54 := by decide +kernel
  have sz : tests54.length = 35 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support54

private def tests55 : List (List ℕ) := [[14], [2], [2], [2], [2], [38], [38], [38], [38, 35], [38, 35], [38, 6], [38, 6], [2, 31, 6], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [41, 6, 10], [41, 6, 10], [41, 6, 10, 4], [41, 6, 10, 4], [41, 6, 10, 4], [41, 6, 10, 4], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [2, 6, 10]]
theorem support55 : Certified choose → ∀ k, 20+k ≤ 55 → Row 55 k := by
  have ok : bandCheck choose 55 0 tests55 := by decide +kernel
  have sz : tests55.length = 36 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support55

private def tests56 : List (List ℕ) := [[14], [2], [2], [2], [2], [2], [38], [38], [38, 35], [38, 35], [38, 6], [38, 6], [2, 31, 6], [2, 6, 10], [41, 10, 6], [2, 6, 10], [41, 10, 6], [41, 10, 6], [41, 10, 6], [41, 6, 10], [41, 6, 10], [41, 6, 10], [41, 6, 10, 2], [41, 6, 10, 2], [41, 6, 10, 2], [41, 6, 10, 2], [41, 6, 10, 2], [41, 6, 10], [41, 6, 10], [41, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [4, 6, 10], [2, 6, 10], [2, 6, 10]]
theorem support56 : Certified choose → ∀ k, 20+k ≤ 56 → Row 56 k := by
  have ok : bandCheck choose 56 0 tests56 := by decide +kernel
  have sz : tests56.length = 37 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support56

private def tests57 : List (List ℕ) := [[14], [2], [2], [2], [2], [2], [38], [38], [38, 35], [38, 35], [38, 6], [38, 6], [38, 6], [2, 31, 6], [2, 6, 10], [2, 6, 10], [2, 6, 10], [2, 6, 10], [41, 10, 6], [41, 10, 6], [41, 10, 6, 31], [41, 6, 10], [41, 6, 10, 2], [41, 6, 10, 2], [41, 6, 10, 2], [41, 6, 10, 2], [41, 6, 10, 2, 31], [2, 6, 10], [2, 6, 10], [2, 6, 10], [2, 6, 10], [2, 6, 10], [2, 6, 10], [2, 6, 10], [2, 6, 10], [2, 6, 10], [2, 6, 10], [2, 6, 10]]
theorem support57 : Certified choose → ∀ k, 20+k ≤ 57 → Row 57 k := by
  have ok : bandCheck choose 57 0 tests57 := by decide +kernel
  have sz : tests57.length = 38 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support57

private def tests58 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [38], [38], [38, 35], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [2, 6, 10], [2, 6, 10], [2, 6, 10], [2, 6, 10], [2, 10, 6], [41, 10, 6, 31], [41, 10, 6, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10], [2, 6, 10, 31], [2, 6, 31, 38], [2, 6, 31, 41, 38], [41, 6, 10, 2, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10], [2, 6, 10], [2, 6, 10], [2, 36, 6, 10]]
theorem support58 : Certified choose → ∀ k, 20+k ≤ 58 → Row 58 k := by
  have ok : bandCheck choose 58 0 tests58 := by decide +kernel
  have sz : tests58.length = 39 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support58

private def tests59 : List (List ℕ) := [[2], [2], [2], [2], [2], [2], [38], [38], [38], [38, 6], [38, 6], [38, 6], [38, 6], [38, 6], [2, 6, 10], [2, 6, 10], [2, 10, 6], [2, 31, 6, 10], [2, 31, 6, 10], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 31, 38], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 6, 10, 31], [2, 36, 10, 6], [2, 31, 6], [2, 36, 6, 10], [2, 36, 6, 10], [38, 27]]
theorem support59 : Certified choose → ∀ k, 20+k ≤ 59 → Row 59 k := by
  have ok : bandCheck choose 59 0 tests59 := by decide +kernel
  have sz : tests59.length = 40 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support59


end Erdos151.Cap21.Priority
