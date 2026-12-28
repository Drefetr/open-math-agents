import DuoTables173
import DuoSelector173

namespace Erdos151.Cap21.Nested.Duo
open Erdos151.PriceCheck
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests44 : List Plan := [([15], []),([15], []),([18], []),([18], []),([160], []),([123, 21], []),([123, 21], []),([151, 52], []),([230, 52], []),([230, 28, 18], []),([41, 123, 28], []),([61, 28, 123, 41], []),([61, 28, 231, 123], []),([205, 104, 41, 123, 231], []),([201, 104, 123, 230], []),([61, 104, 231, 123], []),([61, 104, 41, 123, 230], []),([61, 104, 41, 123, 151, 119], []),([61, 104, 41, 123, 119, 230], []),([196, 104, 119, 151, 229], []),([196, 104, 229], []),([58, 104], []),([58, 104], []),([58, 104], []),([58, 104], [])]
theorem support44 : Certified choose → ∀ k, 20+k ≤ 44 → Row 44 k := by
  have ok : bandCheck choose 44 0 tests44 := by decide +kernel
  have sz : tests44.length = 25 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support44

private def tests45 : List Plan := [([15], []),([15], []),([18], []),([18], []),([18], []),([18, 21], []),([123, 21], []),([123, 21], []),([123, 52], []),([200, 28, 18], []),([41, 123, 28], []),([41, 28, 123], []),([61, 28, 123, 41], []),([61, 104, 231, 123], []),([61, 104, 231, 123, 41], []),([201, 104, 123, 231], []),([61, 104, 123, 119], []),([61, 104, 119, 123, 151], []),([61, 104, 41, 123, 119, 151], []),([58, 104, 151, 123], []),([58, 104, 180], []),([58, 104], []),([58, 104], []),([58, 104], []),([58, 104], []),([58, 104], [])]
theorem support45 : Certified choose → ∀ k, 20+k ≤ 45 → Row 45 k := by
  have ok : bandCheck choose 45 0 tests45 := by decide +kernel
  have sz : tests45.length = 26 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support45

private def tests46 : List Plan := [([15], []),([15], []),([18], []),([18], []),([18], []),([160], []),([18, 21], []),([94, 52], []),([94, 52], []),([231, 52], []),([231, 28, 18], []),([41, 28, 94], []),([41, 28, 94, 231], []),([61, 231, 104, 18], []),([61, 104, 231, 18, 94], []),([61, 104, 231, 18, 94], []),([201, 104, 231, 18], []),([201, 104, 119, 18, 94, 231], []),([201, 104, 119, 18, 94, 200], []),([58, 104, 119, 18, 94, 180], []),([58, 104, 180], []),([58, 104], []),([58, 104], []),([58, 104], []),([58, 104], []),([58, 104], []),([58, 104], [])]
theorem support46 : Certified choose → ∀ k, 20+k ≤ 46 → Row 46 k := by
  have ok : bandCheck choose 46 0 tests46 := by decide +kernel
  have sz : tests46.length = 27 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support46

private def tests47 : List Plan := [([15], []),([15], []),([18], []),([18], []),([18], []),([160], []),([18, 21], []),([18, 21], []),([18, 21], []),([94, 28], []),([200, 28, 18], []),([200, 28, 94], []),([41, 18, 28], []),([41, 94, 104], []),([201, 18, 28, 200], []),([61, 18, 28, 200, 201], []),([61, 28, 18, 41, 200, 94], []),([41, 18, 28, 200], []),([41, 104, 18, 200], []),([58, 104, 119, 18, 94, 180], []),([58, 104, 180], []),([58, 104], []),([58, 104], []),([58, 104], []),([58, 104], []),([58, 104], []),([58, 104], []),([58, 104], [])]
theorem support47 : Certified choose → ∀ k, 20+k ≤ 47 → Row 47 k := by
  have ok : bandCheck choose 47 0 tests47 := by decide +kernel
  have sz : tests47.length = 28 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support47

private def tests48 : List Plan := [([15], []),([15], []),([18], []),([18], []),([18], []),([160], []),([18, 21], []),([18, 21], []),([18, 21], []),([18, 21], []),([94, 28], []),([94, 28, 41], []),([200, 28, 18], []),([41, 18, 28], []),([41, 18, 28, 94], []),([201, 18, 28, 200], []),([201, 18, 28, 200], []),([61, 18, 28, 41, 200], []),([41, 18, 28, 200], []),([58, 18, 28, 119, 94], []),([58, 28, 180, 18], []),([58, 28, 18], []),([58, 228], []),([58, 228], []),([58, 228], []),([58, 228], []),([58, 228], []),([58, 228, 70], []),([16, 71, 197], [])]
theorem support48 : Certified choose → ∀ k, 20+k ≤ 48 → Row 48 k := by
  have ok : bandCheck choose 48 0 tests48 := by decide +kernel
  have sz : tests48.length = 29 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support48

private def tests49 : List Plan := [([15], []),([15], []),([15], []),([18], []),([18], []),([18], []),([18, 21], []),([18, 21], []),([18, 21], []),([18, 21], []),([94, 28], []),([94, 28], []),([94, 28, 41], []),([200, 18, 28], []),([41, 18, 28], []),([41, 18, 28], []),([201, 18, 28, 200], []),([201, 94, 28, 18, 41], []),([201, 18, 28, 200], []),([201, 18, 28, 119], []),([16, 18, 28, 180], []),([16, 28, 18, 94], []),([16, 28, 18, 183], []),([58, 28, 160], []),([58, 28, 160], []),([58, 28, 160], []),([58, 28, 160], []),([58, 70, 71], []),([16, 71, 197], []),([71, 197], [])]
theorem support49 : Certified choose → ∀ k, 20+k ≤ 49 → Row 49 k := by
  have ok : bandCheck choose 49 0 tests49 := by decide +kernel
  have sz : tests49.length = 30 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support49

private def tests50 : List Plan := [([15], []),([15], []),([15], []),([18], []),([18], []),([18], []),([160], []),([18, 21], []),([18, 21], []),([18, 21], []),([18, 21], []),([18, 21], []),([94, 28], []),([94, 28, 18, 41], []),([41, 18, 28], []),([41, 18, 28], []),([201, 18, 28, 41], []),([201, 18, 28, 41], []),([201, 94, 28, 18, 41], []),([201, 94, 28, 18, 41], []),([16, 18, 28, 103], []),([16, 18, 28, 103], []),([16, 28, 18, 94, 103], []),([16, 28, 160, 183], []),([16, 28, 160], []),([16, 28, 160], []),([58, 28, 160], []),([58, 70, 71], []),([16, 71, 197], []),([16, 71, 197], []),([71, 197], [])]
theorem support50 : Certified choose → ∀ k, 20+k ≤ 50 → Row 50 k := by
  have ok : bandCheck choose 50 0 tests50 := by decide +kernel
  have sz : tests50.length = 31 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support50

private def tests51 : List Plan := [([15], []),([15], []),([15], []),([18], []),([18], []),([18], []),([160], []),([18, 21], []),([18, 21], []),([18, 21], []),([18, 21], []),([18, 21], []),([18, 21], []),([94, 28, 18], []),([94, 28, 18], []),([41, 18, 28], []),([41, 18, 28], []),([201, 18, 28], []),([201, 18, 28, 41], []),([201, 18, 28, 41], []),([201, 18, 28, 103], []),([16, 18, 28, 103], []),([16, 28, 18, 103, 94], []),([16, 160, 52, 103, 70], []),([16, 160, 52, 70], []),([16, 160, 52, 70], []),([16, 160, 52, 70], []),([16, 52, 160, 70], []),([16, 71, 36], []),([16, 71, 197], []),([16, 71, 197], []),([71, 197], [])]
theorem support51 : Certified choose → ∀ k, 20+k ≤ 51 → Row 51 k := by
  have ok : bandCheck choose 51 0 tests51 := by decide +kernel
  have sz : tests51.length = 32 := by decide +kernel
  exact fun cert k h => bandSound (by decide) ok cert k h (Nat.zero_le _) (by rw [sz]; omega)
#print axioms support51


end Erdos151.Cap21.Nested.Duo
