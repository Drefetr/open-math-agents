import Mathlib

/-! A two-coordinate integer projection for the q=55 child floor. -/

namespace Erdos151.Order67.Generalisation12.Luna

/-- The G11 q=55 certificate need not use its entire potential vector at the final
projection.  Its z=30 and z=35 coordinates, together with the bare-edge ceiling, imply z=31. -/
theorem q55_floor_from_two_affine_rows {e m : Nat}
    (hMarked : m ≤ e)
    (hBare : e - m ≤ 179)
    (h30 : 22001 ≤ 100 * e - 30 * m)
    (h35 : 21410 ≤ 100 * e - 35 * m) :
    21897 ≤ 100 * e - 31 * m := by
  let b := e - m
  have he : e = m + b := by dsimp [b]; omega
  have h30' : 2201 ≤ 7 * m + 10 * b := by
    dsimp [b] at *
    rw [he] at h30
    omega
  have h35' : 4282 ≤ 13 * m + 20 * b := by
    dsimp [b] at *
    rw [he] at h35
    omega
  by_contra hBad
  have hBad' : 100 * e - 31 * m ≤ 21896 := by omega
  rw [he] at hBad'
  have hcombine : 8 * (7 * m + 10 * b) + (13 * m + 20 * b) ≤ 21896 := by
    have hid : 8 * (7 * m + 10 * b) + (13 * m + 20 * b) =
        100 * (m + b) - 31 * m := by omega
    rw [hid]
    exact hBad'
  have hg1 : 7 * m + 10 * b = 2201 := by omega
  have hg2 : 4282 ≤ 13 * m + 20 * b := h35'
  have hg2' : 13 * m + 20 * b ≤ 4288 := by omega
  have hm : 114 ≤ m ∧ m ≤ 120 := by omega
  have hmod : 7 * m % 10 = 1 := by omega
  rcases hm with ⟨hmlo, hmhi⟩
  interval_cases m <;> omega

#print axioms q55_floor_from_two_affine_rows

end Erdos151.Order67.Generalisation12.Luna
