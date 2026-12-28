import Tables174
import DownSelector174

namespace Erdos151.Cap21.Down
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests52 : List (List ℕ) := [[11], [11], [5], [5], [95], [95, 18], [95, 18], [5, 18], [43, 18], [43, 18], [43, 18], [43, 18], [43, 18, 27], [43, 18, 27], [5, 18, 27], [5, 18, 27], [5, 18, 27], [8, 18, 92], [8, 92, 7, 51], [8, 7, 92, 45, 84], [8, 7, 92, 45, 84], [8, 7, 92, 45, 9], [8, 7, 92, 45, 9], [8, 7, 92, 45, 9], [8, 7, 61, 45, 9], [8, 7, 61, 45, 9], [8, 7, 61, 45, 9], [30, 7, 45, 9], [30, 7, 45, 9], [30, 7, 53], [30, 7, 53], [30, 7, 53], [30, 7, 53]]
theorem support52 : Certified choose → ∀ k, 20+k ≤ 52 → Row 52 k := by
  have ok : bandCheck choose 52 0 tests52 := by decide +kernel
  have sz : tests52.length = 33 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support52

private def tests53 : List (List ℕ) := [[11], [11], [5], [5], [95], [95], [95, 18], [95, 18], [43, 18], [43, 18], [5, 18, 43], [5, 18, 27], [43, 18, 27], [5, 18, 27], [5, 18, 27], [5, 18, 27], [5, 18, 27], [8, 18, 92], [8, 92, 7, 51], [8, 7, 92, 45, 84], [8, 7, 92, 45, 84], [8, 7, 30, 45, 84], [8, 7, 30, 45, 9], [8, 7, 92, 9, 45], [8, 7, 30, 23], [8, 7, 30, 9, 45], [30, 7, 8, 9, 45], [30, 7, 9, 45], [30, 7, 9, 45], [30, 7, 53], [30, 7, 53], [30, 7, 53], [30, 7, 53], [30, 7, 53]]
theorem support53 : Certified choose → ∀ k, 20+k ≤ 53 → Row 53 k := by
  have ok : bandCheck choose 53 0 tests53 := by decide +kernel
  have sz : tests53.length = 34 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support53

private def tests54 : List (List ℕ) := [[11], [11], [5], [5], [95], [95], [95, 18], [95, 18], [43, 18], [5, 18], [5, 18, 43], [5, 18, 27], [5, 18, 27], [5, 18, 27], [5, 18, 27], [5, 18, 27], [5, 18, 27], [8, 18, 92], [8, 92, 7, 51], [8, 7, 92, 84, 74], [8, 7, 92, 84, 74], [8, 7, 30, 84, 74], [8, 7, 30, 9, 74], [8, 7, 30, 9, 74], [8, 7, 30, 23], [8, 7, 30, 23], [30, 7, 23], [30, 7, 9, 23], [30, 7, 9, 23], [30, 7, 53], [30, 7, 53], [30, 7, 53], [30, 7, 53], [30, 7, 53], [30, 7, 23]]
theorem support54 : Certified choose → ∀ k, 20+k ≤ 54 → Row 54 k := by
  have ok : bandCheck choose 54 0 tests54 := by decide +kernel
  have sz : tests54.length = 35 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support54

private def tests55 : List (List ℕ) := [[11], [11], [5], [5], [95], [95], [95, 18], [95, 18], [95, 18], [5, 18], [5, 18, 27], [5, 18, 27], [5, 18, 27], [8, 18, 95], [5, 18, 27], [5, 18, 27], [5, 18, 95, 8], [8, 9, 7, 18], [8, 7, 9, 5, 51], [8, 7, 9, 5, 74], [8, 7, 9, 5, 74], [8, 7, 9, 74, 30], [8, 7, 30, 9, 74], [8, 7, 30, 9, 74], [8, 7, 30, 23], [8, 7, 9, 5, 23], [8, 7, 30, 23], [30, 7, 23], [30, 7, 23], [30, 7, 53], [30, 7, 53], [30, 7, 53], [30, 7, 53], [30, 7, 53], [30, 7, 23], [19, 7, 23]]
theorem support55 : Certified choose → ∀ k, 20+k ≤ 55 → Row 55 k := by
  have ok : bandCheck choose 55 0 tests55 := by decide +kernel
  have sz : tests55.length = 36 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support55

private def tests56 : List (List ℕ) := [[11], [11], [5], [5], [95], [95], [95, 18], [95, 18], [95, 18], [95, 18], [5, 67, 27], [5, 18, 95], [5, 18, 95], [8, 18, 95], [8, 18, 95], [5, 18, 95], [8, 18, 95], [8, 9, 7, 67], [8, 7, 9, 5, 51], [8, 7, 9, 5, 74], [8, 7, 9, 5, 74], [8, 7, 9, 74, 30], [8, 7, 9, 30, 74], [8, 7, 30, 23], [8, 7, 30, 23], [8, 7, 30, 23], [88, 7, 23], [88, 7, 9, 23], [88, 7, 9, 23], [88, 7, 9, 23], [30, 7, 23], [30, 7, 23], [30, 7, 23], [30, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23]]
theorem support56 : Certified choose → ∀ k, 20+k ≤ 56 → Row 56 k := by
  have ok : bandCheck choose 56 0 tests56 := by decide +kernel
  have sz : tests56.length = 37 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support56

private def tests57 : List (List ℕ) := [[11], [11], [5], [5], [95], [95], [95], [95, 18], [95, 18], [95, 18], [5, 67, 43], [5, 18, 95], [5, 18, 95], [8, 18, 95], [8, 18, 95], [8, 18, 95], [8, 18, 95], [8, 7, 9, 67], [8, 9, 7, 23], [8, 7, 9, 5, 23], [8, 7, 9, 5, 23], [8, 7, 9, 23, 30], [8, 7, 9, 30, 23], [8, 7, 9, 23, 30], [8, 7, 23, 30], [8, 7, 30, 23], [8, 7, 30, 23], [88, 7, 23], [88, 7, 9, 23], [88, 7, 9, 23], [88, 7, 23, 30], [30, 7, 23], [30, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23]]
theorem support57 : Certified choose → ∀ k, 20+k ≤ 57 → Row 57 k := by
  have ok : bandCheck choose 57 0 tests57 := by decide +kernel
  have sz : tests57.length = 38 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support57

private def tests58 : List (List ℕ) := [[11], [11], [5], [5], [95], [95], [95], [95, 18], [95, 18], [95, 18], [95, 18, 5], [5, 18, 95], [8, 18, 95], [8, 18, 95], [8, 18, 95], [8, 18, 95], [8, 9, 7, 23], [8, 7, 9, 23], [8, 9, 7, 23], [8, 9, 7, 23], [8, 7, 9, 23, 95], [8, 9, 7, 23], [8, 7, 9, 23, 30], [8, 7, 9, 23, 30], [8, 7, 9, 23, 30], [8, 7, 23, 30], [88, 7, 9, 23], [88, 7, 9, 23], [88, 7, 23], [88, 7, 9, 23], [88, 7, 23, 30], [88, 7, 23, 30], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23]]
theorem support58 : Certified choose → ∀ k, 20+k ≤ 58 → Row 58 k := by
  have ok : bandCheck choose 58 0 tests58 := by decide +kernel
  have sz : tests58.length = 39 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support58

private def tests59 : List (List ℕ) := [[11], [11], [5], [5], [95], [95], [95], [95, 18], [95, 18], [95, 18], [95, 18], [8, 67, 95], [8, 18, 95], [8, 18, 95], [8, 18, 95], [8, 18, 95], [8, 9, 7, 23], [8, 9, 7, 23], [8, 9, 7, 23], [8, 9, 7, 23], [8, 9, 7, 23], [8, 9, 7, 23], [8, 7, 9, 23, 95], [8, 7, 9, 23, 95], [8, 7, 9, 23, 42], [88, 7, 23], [88, 7, 23], [88, 7, 9, 23], [88, 7, 9, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23]]
theorem support59 : Certified choose → ∀ k, 20+k ≤ 59 → Row 59 k := by
  have ok : bandCheck choose 59 0 tests59 := by decide +kernel
  have sz : tests59.length = 40 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support59


end Erdos151.Cap21.Down
