import Tables174
import DownSelector174

namespace Erdos151.Cap21.Down
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests28 : List (List ℕ) := [[11], [11], [52], [99, 18], [99, 18], [52, 58], [52, 58, 99], [85, 58, 99], [85, 58, 11, 18, 99, 100]]
theorem support28 : Certified choose → ∀ k, 20+k ≤ 28 → Row 28 k := by
  have ok : bandCheck choose 28 0 tests28 := by decide +kernel
  have sz : tests28.length = 9 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support28

private def tests29 : List (List ℕ) := [[11], [11], [52], [52], [99, 18], [52, 58], [52, 58, 99], [52, 58, 99], [85, 58, 99, 52], [101, 58, 11, 18, 98, 103]]
theorem support29 : Certified choose → ∀ k, 20+k ≤ 29 → Row 29 k := by
  have ok : bandCheck choose 29 0 tests29 := by decide +kernel
  have sz : tests29.length = 10 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support29

private def tests30 : List (List ℕ) := [[11], [11], [52], [87], [52, 18], [52, 58], [52, 58, 99], [103, 58, 99], [101, 58, 75], [101, 58, 75, 18], [101, 89, 75, 77]]
theorem support30 : Certified choose → ∀ k, 20+k ≤ 30 → Row 30 k := by
  have ok : bandCheck choose 30 0 tests30 := by decide +kernel
  have sz : tests30.length = 11 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support30

private def tests31 : List (List ℕ) := [[11], [11], [52], [87, 18], [5, 18], [87, 58, 5], [87, 58, 49], [66, 58, 49], [66, 58, 49, 18], [66, 89, 49, 58], [66, 89, 104, 77], [28, 18, 97, 46]]
theorem support31 : Certified choose → ∀ k, 20+k ≤ 31 → Row 31 k := by
  have ok : bandCheck choose 31 0 tests31 := by decide +kernel
  have sz : tests31.length = 12 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support31

private def tests32 : List (List ℕ) := [[11], [11], [87], [5, 18], [5, 18], [87, 58, 5], [66, 58, 5, 18], [66, 89, 49, 5], [66, 18, 49, 89, 77], [66, 18, 49, 77, 46], [66, 18, 104, 77, 46], [28, 18, 46, 81, 65], [81, 18, 46, 65]]
theorem support32 : Certified choose → ∀ k, 20+k ≤ 32 → Row 32 k := by
  have ok : bandCheck choose 32 0 tests32 := by decide +kernel
  have sz : tests32.length = 13 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support32

private def tests33 : List (List ℕ) := [[11], [11], [5], [5, 18], [5, 18], [5, 18], [66, 18, 5, 27], [66, 18, 5, 27], [66, 18, 49, 5, 46], [66, 18, 49, 46, 5], [66, 18, 49, 91], [28, 18, 65, 46], [28, 18, 91, 46], [28, 18, 91, 72]]
theorem support33 : Certified choose → ∀ k, 20+k ≤ 33 → Row 33 k := by
  have ok : bandCheck choose 33 0 tests33 := by decide +kernel
  have sz : tests33.length = 14 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support33

private def tests34 : List (List ℕ) := [[11], [11], [5], [5, 18], [5, 18], [5, 18], [5, 18, 27], [66, 18, 5, 27], [66, 18, 5, 27], [66, 18, 5, 27], [66, 18, 49, 5, 46], [28, 18, 46, 93, 102], [28, 18, 46, 65, 93], [28, 18, 91, 46], [28, 18, 91, 72]]
theorem support34 : Certified choose → ∀ k, 20+k ≤ 34 → Row 34 k := by
  have ok : bandCheck choose 34 0 tests34 := by decide +kernel
  have sz : tests34.length = 15 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support34

private def tests35 : List (List ℕ) := [[11], [11], [5], [5, 18], [5, 18], [5, 18], [5, 18], [5, 18, 27], [66, 18, 5, 27], [66, 18, 5, 27], [66, 18, 5, 27], [28, 18, 102, 46], [28, 18, 46, 59], [28, 18, 46, 59], [28, 18, 46, 59], [28, 18, 91, 72]]
theorem support35 : Certified choose → ∀ k, 20+k ≤ 35 → Row 35 k := by
  have ok : bandCheck choose 35 0 tests35 := by decide +kernel
  have sz : tests35.length = 16 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support35


end Erdos151.Cap21.Down
