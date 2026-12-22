import Order67PackedRawScreen

/-! Certified local raw cap reductions followed by a global XII screen. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- Lower one optimistic spoke cap, keeping the labeled bare graph fixed. -/
def lowerSpokeCap (U : DegreeSixLabel) (x : Fin 14) : DegreeSixLabel where
  mask := U.mask
  spokes i := if i = x then U.spokes i - 1 else U.spokes i

/-- Execute local grade exclusions in order, then screen all global XII rows. -/
def spokeRawCutsCheck : DegreeSixLabel → List (Fin 14) → Bool
  | U, [] => packedGlobalRawCheck U
  | U, x :: xs =>
      decide (9 ≤ packedGrade U x ∧ 0 < U.spokes x) &&
        packedGradeRawCheck U x (packedGrade U x) && spokeRawCutsCheck (lowerSpokeCap U x) xs

variable {n : Nat} {G : SimpleGraph (Fin n)} {e : Fin 14 ↪ Fin n}

/-- The executable check excludes every actual XII compatible with the
initial bare graph and optimistic spoke caps. -/
theorem spokeRawCutsCheck_sound {L U : DegreeSixLabel} (h : DegreeSixAmbient G e L)
    (hMask : L.mask = U.mask) (hCaps : ∀ i, L.spokes i ≤ U.spokes i)
    (hSpokes : ∀ i, L.spokes i ≤ 8) {K : Finset (Fin n)}
    (hInd : G.IsIndepSet K) (hLocal : OrdinaryLocal G K) (hSize : K.card = 12)
    (cuts : List (Fin 14)) (hCheck : spokeRawCutsCheck U cuts = true) : False := by
  induction cuts generalizing U with
  | nil =>
      have hAdj : U.neighbors = L.neighbors := by
        funext i
        simp only [DegreeSixLabel.neighbors, ← hMask]
      have hGrade (i : Fin 14) : L.grade i ≤ U.grade i := by
        simp only [DegreeSixLabel.grade, hAdj]
        exact Nat.add_le_add_left (hCaps i) _
      obtain ⟨hIndS, hWidth, hRaw⟩ := degreeSix_global_cap_raw_budget h hInd hLocal hSize U.grade hGrade
      exact packedGlobalRawCheck_sound hCheck (by simpa only [hAdj] using hIndS) hWidth
        (by simpa only [hAdj] using hRaw)
  | cons x xs ih =>
      have hAnd : (decide (9 ≤ U.grade x ∧ 0 < U.spokes x) &&
          packedGradeRawCheck U x (U.grade x)) = true ∧
          spokeRawCutsCheck (lowerSpokeCap U x) xs = true := by
        simpa only [spokeRawCutsCheck, Bool.and_eq_true, packedGrade_eq] using hCheck
      have hParts : decide (9 ≤ U.grade x ∧ 0 < U.spokes x) = true ∧
          packedGradeRawCheck U x (U.grade x) = true := by
        simpa only [Bool.and_eq_true] using hAnd.1
      have hPositive : 9 ≤ U.grade x ∧ 0 < U.spokes x := of_decide_eq_true hParts.1
      have hAdj : U.neighbors = L.neighbors := by
        funext i
        simp only [DegreeSixLabel.neighbors, ← hMask]
      have hGrade (i : Fin 14) : L.grade i ≤ U.grade i := by
        simp only [DegreeSixLabel.grade, hAdj]
        exact Nat.add_le_add_left (hCaps i) _
      have hNot := packedGradeRawCheck_no_center h hAdj hGrade hSpokes hPositive.1 hParts.2
      have hStrict : L.spokes x < U.spokes x := by
        have hx := hGrade x
        have hne := hNot
        simp only [DegreeSixLabel.grade, hAdj] at hx hne
        omega
      apply ih (U := lowerSpokeCap U x) hMask
      · intro i
        by_cases hi : i = x
        · subst i
          simp only [lowerSpokeCap, ↓reduceIte]
          omega
        · simpa [lowerSpokeCap, hi] using hCaps i
      · exact hAnd.2

end Erdos151.Order67
