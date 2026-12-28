import Tables175
import PrioritySelector175

namespace Erdos151.Cap21.Priority
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests28 : List (List ℕ) := [[14], [14], [28], [28], [28, 35], [42, 35], [42, 35], [14, 35, 28], [14, 35, 28]]
theorem support28 : Certified choose → ∀ k, 20+k ≤ 28 → Row 28 k := by
  have ok : bandCheck choose 28 0 tests28 := by decide +kernel
  have sz : tests28.length = 9 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support28

private def tests29 : List (List ℕ) := [[14], [14], [14], [28], [28, 35], [28, 35, 14], [42, 35], [42, 35], [42, 35, 28], [42, 35, 28]]
theorem support29 : Certified choose → ∀ k, 20+k ≤ 29 → Row 29 k := by
  have ok : bandCheck choose 29 0 tests29 := by decide +kernel
  have sz : tests29.length = 10 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support29

private def tests30 : List (List ℕ) := [[14], [14], [14], [28], [28, 35], [42, 35], [42, 35], [42, 35], [42, 35, 28], [42, 35, 28], [42, 35, 28, 37]]
theorem support30 : Certified choose → ∀ k, 20+k ≤ 30 → Row 30 k := by
  have ok : bandCheck choose 30 0 tests30 := by decide +kernel
  have sz : tests30.length = 11 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support30

private def tests31 : List (List ℕ) := [[14], [14], [14], [28], [28, 35], [42, 35], [42, 35], [42, 35], [42, 35, 28], [42, 35, 28], [42, 35, 28, 37], [14, 35, 37, 28]]
theorem support31 : Certified choose → ∀ k, 20+k ≤ 31 → Row 31 k := by
  have ok : bandCheck choose 31 0 tests31 := by decide +kernel
  have sz : tests31.length = 12 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support31

private def tests32 : List (List ℕ) := [[14], [14], [14], [28], [28, 35], [4, 35], [42, 35], [42, 35, 28], [42, 35, 28], [42, 35, 28], [42, 35, 28], [37, 35, 14, 28], [37, 29, 43, 20]]
theorem support32 : Certified choose → ∀ k, 20+k ≤ 32 → Row 32 k := by
  have ok : bandCheck choose 32 0 tests32 := by decide +kernel
  have sz : tests32.length = 13 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support32

private def tests33 : List (List ℕ) := [[14], [14], [28], [28], [28, 35], [28, 35, 14], [42, 35], [42, 35, 28], [42, 35, 28], [42, 35, 28], [42, 35, 28], [37, 35, 28], [37, 29, 20], [37, 29, 20, 43]]
theorem support33 : Certified choose → ∀ k, 20+k ≤ 33 → Row 33 k := by
  have ok : bandCheck choose 33 0 tests33 := by decide +kernel
  have sz : tests33.length = 14 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support33

private def tests34 : List (List ℕ) := [[14], [14], [14], [28], [28, 35], [28, 35], [4, 35], [4, 35, 14], [42, 35, 28], [42, 35, 28], [42, 35, 28], [42, 35, 28], [37, 29, 20, 39], [37, 29, 20, 4], [37, 29, 20, 4]]
theorem support34 : Certified choose → ∀ k, 20+k ≤ 34 → Row 34 k := by
  have ok : bandCheck choose 34 0 tests34 := by decide +kernel
  have sz : tests34.length = 15 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support34

private def tests35 : List (List ℕ) := [[14], [14], [14], [28], [28, 35], [28, 35], [4, 35], [4, 35], [4, 35], [42, 35, 28], [42, 35, 28], [42, 35, 28], [42, 6, 20, 4, 39], [14, 6, 43, 39], [37, 29, 20, 14], [37, 29, 20]]
theorem support35 : Certified choose → ∀ k, 20+k ≤ 35 → Row 35 k := by
  have ok : bandCheck choose 35 0 tests35 := by decide +kernel
  have sz : tests35.length = 16 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support35


end Erdos151.Cap21.Priority
