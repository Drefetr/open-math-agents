import Tables178
import PairSelector178

namespace Erdos151.Cap21.Paired
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests116 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [0], [0], [0], [0], [11], [43], [43], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [3, 14], [3, 14], [3, 14], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3]]
theorem support116 : Certified choose → ∀ k, 20+k ≤ 116 → Row 116 k := by
  have ok : bandCheck choose 116 0 tests116 := by decide +kernel
  have sz : tests116.length = 97 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support116

private def tests117 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [0], [0], [0], [0], [0], [43], [43], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [3, 14], [3, 14], [3, 14], [3, 14], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3]]
theorem support117 : Certified choose → ∀ k, 20+k ≤ 117 → Row 117 k := by
  have ok : bandCheck choose 117 0 tests117 := by decide +kernel
  have sz : tests117.length = 98 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support117

private def tests118 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [0], [0], [0], [0], [0], [0], [43], [43], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [3, 14], [3, 14], [3, 14], [3, 14], [3, 14], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [0]]
theorem support118 : Certified choose → ∀ k, 20+k ≤ 118 → Row 118 k := by
  have ok : bandCheck choose 118 0 tests118 := by decide +kernel
  have sz : tests118.length = 99 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support118

private def tests119 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [0], [0], [0], [0], [0], [0], [0], [43], [43], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [3, 14], [3, 14], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [0], [0]]
theorem support119 : Certified choose → ∀ k, 20+k ≤ 119 → Row 119 k := by
  have ok : bandCheck choose 119 0 tests119 := by decide +kernel
  have sz : tests119.length = 100 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support119

private def tests120 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [0], [0], [0], [0], [0], [0], [0], [0], [43], [43], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [0], [0], [0]]
theorem support120 : Certified choose → ∀ k, 20+k ≤ 120 → Row 120 k := by
  have ok : bandCheck choose 120 0 tests120 := by decide +kernel
  have sz : tests120.length = 101 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support120

private def tests121 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [0], [0], [0], [0], [0], [0], [0], [0], [43], [43], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [0], [0], [0], [0]]
theorem support121 : Certified choose → ∀ k, 20+k ≤ 121 → Row 121 k := by
  have ok : bandCheck choose 121 0 tests121 := by decide +kernel
  have sz : tests121.length = 102 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support121

private def tests122 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [0], [0], [0], [0], [0], [0], [0], [0], [0], [43], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [0], [0], [0], [0], [0]]
theorem support122 : Certified choose → ∀ k, 20+k ≤ 122 → Row 122 k := by
  have ok : bandCheck choose 122 0 tests122 := by decide +kernel
  have sz : tests122.length = 103 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support122

private def tests123 : List (List ℕ) := [[1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [1], [0], [0], [0], [0], [0], [0], [0], [0], [0], [43], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [43, 14], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3, 14], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [3], [0], [0], [0], [0], [0], [0]]
theorem support123 : Certified choose → ∀ k, 20+k ≤ 123 → Row 123 k := by
  have ok : bandCheck choose 123 0 tests123 := by decide +kernel
  have sz : tests123.length = 104 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support123


end Erdos151.Cap21.Paired
