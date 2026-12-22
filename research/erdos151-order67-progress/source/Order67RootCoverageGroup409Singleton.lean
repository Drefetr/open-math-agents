import Order67SoleIsolateDegreeSixRows

/-! Raw support arithmetic for a singly attached old vertex in topology 409. -/

namespace Erdos151.Order67.RootCoverageGroup409

/-- The local grade-nine row fails at sizes nine through twelve. The outside
choice lies on the degree-three side when the flag left is true. -/
theorem singleton_terminal_arithmetic
    (m w p old out excess sumGrade : Nat) (root left : Bool)
    (hm : m ≤ 3) (hp : p ≤ (if root then 1 else 0) + 1)
    (hWidth : w ≤ p + 2 * m) (hParts : w = (if root then 1 else 0) + old + out)
    (hOld : old ≤ 4) (hRootDisjoint : root = true → old = 0)
    (hOut : out ≤ 5)
    (hHeld : (if root then 1 else 0) < p → left = true)
    (hLarge : 3 < out → left = true)
    (hExcess : left = true → 3 * (out - 2) + (if root then 0 else old - 2) ≤ excess)
    (hGrade : sumGrade ≤ 10 * w)
    (hGradeNoRoot : root = false → sumGrade ≤ 9 * w + 3) :
    5 * (9 + m - w) + sumGrade < degreeSixFloor m + (9 - m - 2) + excess := by
  have hmCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hmCases with rfl | rfl | rfl | rfl
  · cases root <;> simp [degreeSixFloor] at * <;> omega
  · simp only [degreeSixFloor]
    by_cases hw : w ≤ 3
    · omega
    · have hr : root = true := by cases root <;> simp_all <;> omega
      have ho := hRootDisjoint hr
      subst root
      simp only [Bool.true_eq, ↓reduceIte] at *
      have hLeft := hHeld (by omega)
      have hCharge := hExcess hLeft
      omega
  · simp only [degreeSixFloor]
    by_cases hw : w ≤ 4
    · omega
    · cases root
      · have hG := hGradeNoRoot rfl
        simp only [Bool.false_eq_true, ↓reduceIte] at hp
        omega
      · have ho := hRootDisjoint rfl
        simp only [↓reduceIte] at hParts
        have hLeft := hLarge (by omega)
        have hCharge := hExcess hLeft
        simp only [↓reduceIte] at hp hCharge
        omega
  · simp only [degreeSixFloor]
    cases root
    · have hG := hGradeNoRoot rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hp hParts hHeld
      by_cases hw : w ≤ 6
      · omega
      · have hLeft := hHeld (by omega)
        have hCharge := hExcess hLeft
        simp only [Bool.false_eq_true, ↓reduceIte] at hCharge
        omega
    · have ho := hRootDisjoint rfl
      simp only [↓reduceIte] at hParts
      by_cases hw : w ≤ 4
      · omega
      · have hLeft := hLarge (by omega)
        have hCharge := hExcess hLeft
        simp only [↓reduceIte] at hCharge
        omega

end Erdos151.Order67.RootCoverageGroup409
