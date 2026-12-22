import Order67SoleIsolateDegreeSixRows

/-! Support-count inequalities for a complete bipartite outside graph with one
missing edge. -/
namespace Erdos151.Order67.RootCoverageGroup408

/-- The global support on the five-vertex outside side either uses all old
vertices or leaves exactly one old vertex out. In the latter case four old
contacts must be used at two omitted columns. -/
theorem B_side_numeric (i q e t a d L : Nat)
    (hi : i ≤ 5) (hq : q ≤ 5) (he : e ≤ 1 ∧ e ≤ q) (ha : a ≤ 1)
    (hWidth : 6 ≤ i + q)
    (hBudget : d + (q - e) + t + (if i < 5 then 2 - t else 0) +
      (2 * (5 - q) - L) + 2 * (2 - q) + (2 - (q - e + a)) ≤ 4)
    (hSmallD : d ≤ 1 → L ≤ i + d)
    (hTwo : q = 2 → e = 1 → L + a ≤ i + d) :
    2 ≤ q ∧ (i = 5 ∨ (i = 4 ∧ q = 3 ∧ e = 1 ∧ d = 0 ∧ 4 ≤ L)) := by
  have hqPos : 1 ≤ q := by omega
  have hqTwo : 2 ≤ q := by
    by_contra! hn
    have hqOne : q = 1 := by omega
    have hiFive : i = 5 := by omega
    subst q
    subst i
    simp at hBudget
    have hd : d ≤ 1 := by omega
    have hL := hSmallD hd
    omega
  refine ⟨hqTwo, ?_⟩
  by_cases hiFive : i = 5
  · exact Or.inl hiFive
  · have hlt : i < 5 := by omega
    simp only [if_pos hlt] at hBudget
    have hCases : q = 2 ∨ q = 3 ∧ e = 1 := by omega
    rcases hCases with hqTwo' | ⟨hqThree, heOne⟩
    · by_cases heOne : e = 1
      · have hL := hTwo hqTwo' heOne
        omega
      · have hd : d = 0 := by omega
        have hL := hSmallD (by omega)
        omega
    · have hd : d = 0 := by omega
      have hL := hSmallD (by omega)
      exact Or.inr ⟨by omega, hqThree, heOne, hd, by omega⟩

/-- A singly attached old vertex cannot have grade nine once the high
support has the indicated grade and excess bounds. -/
theorem singleton_terminal_arithmetic
    (m w p old out excess sumGrade : Nat) (root : Bool)
    (hm : m ≤ 3) (hp : p ≤ (if root then 1 else 0) + 1)
    (hWidth : w ≤ p + 2 * m) (hParts : w = (if root then 1 else 0) + old + out)
    (hOld : old ≤ 4) (hRootDisjoint : root = true → old = 0) (hOut : out ≤ 5)
    (hExcess : 3 ≤ out →
      2 * (out - 2) + (out - 3) + (if root then 0 else old - 2) ≤ excess)
    (hGrade : sumGrade ≤ 10 * w)
    (hGradeNoRoot : root = false → sumGrade ≤ 9 * w + 3) :
    5 * (9 + m - w) + sumGrade < degreeSixFloor m + (9 - m - 2) + excess := by
  have hmCases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hmCases with rfl | rfl | rfl | rfl
  · cases root <;> simp [degreeSixFloor] at * <;> omega
  · simp only [degreeSixFloor]
    by_cases hw : w ≤ 3
    · omega
    · have hr : root = true := by
        cases root
        · simp at hp
          omega
        · rfl
      have ho := hRootDisjoint hr
      subst root
      simp only [Bool.true_eq, ↓reduceIte] at *
      have hCharge := hExcess (by omega)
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
        have hCharge := hExcess (by omega)
        simp only [↓reduceIte] at hp hCharge
        omega
  · simp only [degreeSixFloor]
    cases root
    · have hG := hGradeNoRoot rfl
      simp only [Bool.false_eq_true, ↓reduceIte] at hp hParts
      by_cases hw : w ≤ 6
      · omega
      · have hCharge := hExcess (by omega)
        simp only [Bool.false_eq_true, ↓reduceIte] at hCharge
        omega
    · have ho := hRootDisjoint rfl
      simp only [↓reduceIte] at hParts
      by_cases hw : w ≤ 4
      · omega
      · have hCharge := hExcess (by omega)
        simp only [↓reduceIte] at hCharge
        omega

end Erdos151.Order67.RootCoverageGroup408
