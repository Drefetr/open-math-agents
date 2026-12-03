import Order67PackingArithmetic

/-!
# Numerical profiles for the eleven-anchor replay

This module proves that the explicit integer inequalities below admit only the
52 profiles consumed by `Order67ElevenAnchorCheck.py` at effective sum at most 73.
The graph-to-inequality implications and the adjacency rejection of these profiles
are separate obligations. No conclusion about arbitrary graphs is assumed here.

Source: `Erdos 151 Order 67 Proof.md`, "Eleven-anchor refinement with finite
adjacency checks", pinned research commit bd98292575188b4356e04fbd81075f715d67d508.
-/

namespace Erdos151.Order67

/-- A row records residual order, residual edges, and counts of private groups
of sizes zero, one, two, and three, in that order. -/
def elevenAnchorProfiles : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(6, 7, 0, 2, 0, 9),
   (5, 4, 0, 1, 1, 9),
   (5, 4, 0, 0, 3, 8),
   (5, 5, 0, 1, 1, 9),
   (6, 7, 1, 1, 0, 9),
   (6, 7, 1, 0, 2, 8),
   (6, 7, 0, 2, 1, 8),
   (6, 7, 0, 1, 3, 7),
   (6, 7, 0, 0, 5, 6),
   (6, 8, 0, 2, 1, 8),
   (6, 8, 0, 1, 3, 7),
   (4, 2, 0, 1, 0, 10),
   (4, 2, 0, 0, 2, 9),
   (4, 3, 0, 1, 0, 10),
   (4, 3, 0, 0, 2, 9),
   (5, 4, 1, 0, 1, 9),
   (5, 4, 0, 2, 0, 9),
   (5, 4, 0, 1, 2, 8),
   (5, 4, 0, 0, 4, 7),
   (5, 5, 1, 0, 1, 9),
   (5, 5, 0, 2, 0, 9),
   (5, 5, 0, 1, 2, 8),
   (5, 5, 0, 0, 4, 7),
   (5, 6, 0, 2, 0, 9),
   (5, 6, 0, 1, 2, 8),
   (5, 6, 0, 0, 4, 7),
   (5, 7, 0, 2, 0, 9),
   (6, 6, 0, 3, 0, 8),
   (6, 6, 0, 2, 2, 7),
   (6, 6, 0, 1, 4, 6),
   (6, 6, 0, 0, 6, 5),
   (6, 7, 2, 0, 0, 9),
   (6, 7, 1, 1, 1, 8),
   (6, 7, 1, 0, 3, 7),
   (6, 7, 0, 3, 0, 8),
   (6, 7, 0, 2, 2, 7),
   (6, 7, 0, 1, 4, 6),
   (6, 7, 0, 0, 6, 5),
   (6, 8, 2, 0, 0, 9),
   (6, 8, 1, 1, 1, 8),
   (6, 8, 1, 0, 3, 7),
   (6, 8, 0, 3, 0, 8),
   (6, 8, 0, 2, 2, 7),
   (6, 8, 0, 1, 4, 6),
   (6, 8, 0, 0, 6, 5),
   (6, 9, 1, 1, 1, 8),
   (6, 9, 0, 3, 0, 8),
   (6, 9, 0, 2, 2, 7),
   (6, 9, 0, 1, 4, 6),
   (6, 9, 0, 0, 6, 5),
   (6, 10, 0, 3, 0, 8),
   (6, 10, 0, 2, 2, 7)]

/-- The list has exactly the number of rows reported by the pinned replay. -/
theorem eleven_anchor_profiles_length : elevenAnchorProfiles.length = 52 := by
  decide

set_option maxHeartbeats 4000000 in
/-- Coverage of the numerical profile list from explicit arithmetic premises.
The graph-level derivation of these premises is deliberately outside this theorem. -/
theorem eleven_anchor_budget_le_73_profiles {z e c0 c1 c2 c3 : ℕ}
    (hz : z ≤ 8)
    (hgroups : c0 + c1 + c2 + c3 = 11)
    (hprivate : tenAnchorPrivateCount c1 c2 c3 0 ≤ 56 - z)
    (hedges : elevenAnchorResidualEdgeFloor z ≤ e)
    (hbudget : 2 * e + (z - 3) * c2 + elevenSaturatedCost z e * c3 ≤ 12 * z)
    (hcombined : 2 * e + (z - 3) * c2 + elevenSaturatedCost z e * c3 + z ≤
      12 * z + 2 * c0 + (2 - (z - 5)) * c1)
    (heffective : 2 * (56 - z) - tenAnchorPrivateCount c1 c2 c3 0 ≤ 73) :
    (z, e, c0, c1, c2, c3) ∈ elevenAnchorProfiles := by
  have hlinear : 2 * (56 - z) ≤ 73 + tenAnchorPrivateCount c1 c2 c3 0 := by omega
  clear heffective
  have hzRange : 4 ≤ z ∧ z ≤ 6 := by
    interval_cases z <;> by_cases he : e = 6 <;>
      norm_num [he, elevenSaturatedCost, Nat.max_def] at hbudget <;>
      norm_num [he, elevenSaturatedCost, Nat.max_def] at hcombined <;>
      norm_num [elevenAnchorResidualEdgeFloor] at hedges <;>
      norm_num [tenAnchorPrivateCount] at hprivate <;>
      norm_num [tenAnchorPrivateCount] at hlinear <;>
      omega
  rcases hzRange with ⟨hzLower, hzUpper⟩
  have hdeficit_z : 3 * c0 + 2 * c1 + c2 + 6 ≤ 2 * z := by
    simp only [tenAnchorPrivateCount] at hlinear
    omega
  have hdeficit : 3 * c0 + 2 * c1 + c2 ≤ 6 := by omega
  have hc0 : c0 ≤ 2 := by omega
  have hc1 : c1 ≤ 3 := by omega
  have hc2 : c2 ≤ 6 := by omega
  interval_cases z <;> interval_cases c0 <;> interval_cases c1 <;>
    interval_cases c2 <;> (try omega) <;> by_cases he : e = 6 <;>
    norm_num [he, elevenSaturatedCost, Nat.max_def] at hbudget <;>
    norm_num [he, elevenSaturatedCost, Nat.max_def] at hcombined <;>
    norm_num [elevenAnchorResidualEdgeFloor] at hedges <;>
    norm_num [tenAnchorPrivateCount] at hprivate <;>
    norm_num [tenAnchorPrivateCount] at hlinear <;>
    simp [elevenAnchorProfiles] <;>
    omega


end Erdos151.Order67
