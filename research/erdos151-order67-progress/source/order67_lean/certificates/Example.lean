import order67_lean.certificates.Core

namespace Erdos151.Order67.Certificates.Example

def pair (a b : Int) : Coeff 2 := fun i => if i.val = 0 then a else b

def rows : List (Row 2) := [⟨pair 2 (-1), 3⟩, ⟨pair 0 3, 6⟩]
def target : Row 2 := ⟨pair 6 0, 15⟩

theorem valid : check rows [3, 1] target = true := by decide

/-- 2x - y ≤ 3 and 3y ≤ 6 imply 6x ≤ 15, hence x ≤ 2. -/
theorem two {x y : Int} (h : 2 * x - y ≤ 3) (k : 3 * y ≤ 6) : x ≤ 2 := by
  have hx : Feasible rows (pair x y) := by
    intro r hr
    simp [rows] at hr
    rcases hr with rfl | rfl
    · change 2 * x + (-1 * y + 0) ≤ 3
      omega
    · change 0 * x + (3 * y + 0) ≤ 6
      omega
  have h6 := check_sound valid hx
  change 6 * x + (0 * y + 0) ≤ 15 at h6
  exact floor_bound (b := x) (scale := 6) (upper := 15) (by decide) (by omega)

def impossible : List (Row 2) := rows ++ [⟨pair (-6) 0, -16⟩]

theorem impossible_sound {x : Coeff 2} (hx : Feasible impossible x) : False :=
  refute_sound (weights := [3, 1, 1]) (by decide) hx

end Erdos151.Order67.Certificates.Example
