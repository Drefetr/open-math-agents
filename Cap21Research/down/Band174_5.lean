import Tables174
import DownSelector174

namespace Erdos151.Cap21.Down
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests60 : List (List ℕ) := [[11], [11], [5], [5], [95], [95], [95], [95, 18], [95, 18], [95, 18], [95, 18], [42, 67], [8, 18, 95], [8, 18, 95], [8, 18, 95], [8, 18, 95], [8, 9, 7, 23], [8, 9, 7, 23], [8, 9, 7, 23], [8, 9, 7, 23], [8, 9, 7, 23], [8, 9, 7, 23], [8, 7, 9, 23, 95], [8, 7, 9, 23, 95], [88, 7, 23], [88, 7, 23], [88, 7, 23], [88, 7, 23], [88, 7, 9, 23], [88, 53, 7, 9, 34], [19, 7, 23], [19, 7, 23], [19, 7, 23, 34], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 34]]
theorem support60 : Certified choose → ∀ k, 20+k ≤ 60 → Row 60 k := by
  have ok : bandCheck choose 60 0 tests60 := by decide +kernel
  have sz : tests60.length = 41 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support60

private def tests61 : List (List ℕ) := [[11], [11], [5], [8], [95], [95], [95], [95, 18], [95, 18], [95, 18], [95, 18], [95, 18], [8, 18, 95], [8, 18, 95], [8, 18, 95], [42, 41, 9], [8, 9, 41], [8, 9, 7, 23], [8, 9, 7, 23], [8, 7, 9, 23, 42], [8, 9, 7, 23], [8, 9, 7, 23], [42, 7, 9, 23], [88, 7, 23], [88, 7, 23], [88, 7, 23], [88, 7, 23], [88, 7, 23], [88, 53, 7, 9, 34], [19, 53, 34, 26], [19, 53, 34], [19, 53, 34], [19, 34, 53], [19, 53, 34], [19, 7, 23, 34], [19, 7, 23, 34], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 34, 23], [53, 7]]
theorem support61 : Certified choose → ∀ k, 20+k ≤ 61 → Row 61 k := by
  have ok : bandCheck choose 61 0 tests61 := by decide +kernel
  have sz : tests61.length = 42 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support61

private def tests62 : List (List ℕ) := [[11], [11], [5], [8], [95], [95], [95], [95, 18], [95, 18], [95, 18], [95, 18], [95, 18], [42, 67], [8, 18, 95], [8, 67, 95, 7], [42, 9, 7], [42, 41, 9], [8, 9, 7, 67], [8, 9, 7, 23], [8, 7, 9, 23, 42], [8, 7, 9, 23, 95], [42, 7, 9, 23], [42, 7, 9, 23], [88, 7, 23], [88, 7, 23], [88, 7, 23], [88, 7, 23], [88, 23, 26, 34, 53], [19, 53, 34, 26], [19, 53, 26, 34], [19, 34, 53], [19, 34, 53], [19, 34, 53], [19, 34, 53], [19, 34, 53], [19, 34, 53], [19, 26, 23, 34], [19, 7, 23], [19, 7, 23], [19, 7, 23], [19, 34, 23], [19, 26], [53, 7]]
theorem support62 : Certified choose → ∀ k, 20+k ≤ 62 → Row 62 k := by
  have ok : bandCheck choose 62 0 tests62 := by decide +kernel
  have sz : tests62.length = 43 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support62

private def tests63 : List (List ℕ) := [[11], [11], [5], [8], [95], [95], [95], [95, 18], [95, 18], [95, 18], [95, 18], [95, 18], [95, 18], [88, 18, 95], [8, 67, 95, 7], [42, 9, 7], [42, 41, 9], [42, 7, 9, 67], [8, 9, 7, 23], [8, 7, 9, 23, 42], [8, 7, 9, 23, 95], [8, 7, 9, 23, 42], [88, 7, 23], [88, 7, 23], [88, 7, 23], [88, 23, 7, 34], [88, 23, 34, 26, 53], [88, 23, 26, 34, 53], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 34, 26], [19, 34, 53], [19, 34, 53], [19, 34, 53], [19, 34, 53], [19, 34, 53], [19, 26, 23, 34], [19, 26, 23, 34], [19, 26, 23, 34], [19, 7, 23], [19, 34, 23], [19, 7, 26], [53, 7], [53, 7]]
theorem support63 : Certified choose → ∀ k, 20+k ≤ 63 → Row 63 k := by
  have ok : bandCheck choose 63 0 tests63 := by decide +kernel
  have sz : tests63.length = 44 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support63

private def tests64 : List (List ℕ) := [[11], [11], [5], [8], [95], [95], [95], [95, 18], [95, 18], [95, 18], [95, 18], [42, 67], [95, 18], [42, 18, 95], [88, 67, 7], [42, 67, 7, 95], [42, 41, 9], [42, 41, 9], [42, 7, 9, 23], [42, 7, 9, 23], [42, 7, 9, 23], [42, 7, 9, 23], [42, 7, 9, 23], [88, 7, 23], [88, 23, 7, 34], [88, 23, 34, 41, 53], [88, 23, 34, 53, 26], [19, 26, 23, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 34, 53], [19, 34, 53], [19, 34, 53], [19, 34, 53], [19, 34, 53], [19, 34, 53], [19, 26, 23, 34], [19, 26, 23, 34], [19, 26, 34], [19, 34, 23], [19, 7, 26], [53, 7], [53, 7], [53, 7]]
theorem support64 : Certified choose → ∀ k, 20+k ≤ 64 → Row 64 k := by
  have ok : bandCheck choose 64 0 tests64 := by decide +kernel
  have sz : tests64.length = 45 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support64

private def tests65 : List (List ℕ) := [[11], [1], [1], [8], [95], [95], [95], [95, 18], [95, 18], [95, 18], [95, 18], [95, 18], [42, 67], [42, 67, 7], [42, 67, 7], [42, 67, 7, 95], [42, 41, 9], [42, 41, 9], [42, 7, 9, 23], [42, 9, 41, 23, 34], [42, 9, 41, 23, 34], [42, 9, 41, 23, 34], [42, 9, 41, 23, 34], [88, 23, 41, 34], [88, 23, 41, 34], [88, 23, 41, 34], [88, 23, 34, 26, 53], [19, 26, 23, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 34, 26], [19, 53, 34, 26], [19, 53, 34, 26], [19, 53, 34, 26], [19, 34, 53], [19, 34, 53], [19, 26, 23, 34], [19, 26, 23, 34], [19, 26, 34], [19, 34, 23], [19, 7, 26], [16, 7], [53, 7], [53, 7], [53, 7]]
theorem support65 : Certified choose → ∀ k, 20+k ≤ 65 → Row 65 k := by
  have ok : bandCheck choose 65 0 tests65 := by decide +kernel
  have sz : tests65.length = 46 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support65

private def tests66 : List (List ℕ) := [[11], [1], [1], [8], [95], [95], [95], [95], [95, 18], [95, 18], [95, 18], [95, 18], [70, 67], [42, 67, 7], [42, 67, 7], [88, 67, 7], [42, 41, 95], [42, 41, 9], [42, 41, 9], [42, 9, 41, 23, 69], [42, 9, 41, 23, 69], [42, 9, 41, 23, 34], [42, 9, 41, 23, 34], [88, 23, 41, 34], [88, 23, 41, 34], [88, 23, 41, 34], [88, 23, 34, 26, 53], [19, 26, 23, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 34, 26], [19, 34, 53], [19, 26, 23, 34], [19, 26, 23, 34], [19, 26, 23, 34], [19, 26, 34], [19, 26, 34], [16, 7], [53, 7], [53, 7], [53, 7], [53, 7]]
theorem support66 : Certified choose → ∀ k, 20+k ≤ 66 → Row 66 k := by
  have ok : bandCheck choose 66 0 tests66 := by decide +kernel
  have sz : tests66.length = 47 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support66

private def tests67 : List (List ℕ) := [[11], [1], [1], [8], [95], [95], [95], [95], [95, 18], [95, 18], [95, 18], [95, 67], [70, 67], [70, 67], [42, 67, 7], [42, 67, 7], [88, 67, 7], [42, 67, 9, 41], [42, 41, 9], [42, 9, 41, 23, 69], [42, 9, 41, 23, 69], [42, 9, 41, 23, 69], [88, 9, 41, 23, 34], [88, 23, 41, 34], [88, 23, 41, 34], [88, 23, 34, 53, 26], [19, 23, 26, 34, 53], [19, 26, 23], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 53, 26, 34], [19, 26, 23, 34], [19, 26, 23, 34], [19, 26, 34], [19, 26, 34], [16, 26], [16, 7], [53, 7], [53, 7], [53, 7], [53, 7]]
theorem support67 : Certified choose → ∀ k, 20+k ≤ 67 → Row 67 k := by
  have ok : bandCheck choose 67 0 tests67 := by decide +kernel
  have sz : tests67.length = 48 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support67


end Erdos151.Cap21.Down
