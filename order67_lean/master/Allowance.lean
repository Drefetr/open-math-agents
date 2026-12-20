import order67_lean.master.Payment

namespace Erdos151.Order67.Master

def allowance : Nat → Int → Int
  | 0, g => 5 + g / 27
  | n+1, g =>
    let u := g / (28 + (n : Int))
    2 * u + allowance n (g + 13 - 2 * u)

/-- A change of at most two in the available debt can increase the
allowance by at most two. At a quotient jump the recursive inputs occur
in the opposite order. -/
private theorem allowance_pair {n : Nat} {g h : Int} (le : g ≤ h) (hi : h ≤ g + 2) :
    allowance n g ≤ allowance n h ∧ allowance n h ≤ allowance n g + 2 := by
  induction n generalizing g h with
  | zero =>
    simp only [allowance]
    omega
  | succ n ih =>
    let d : Int := 28 + n
    have pos : 0 < d := by unfold d; omega
    have mono := Int.ediv_le_ediv pos le
    have top := Int.ediv_le_ediv pos (show h ≤ g + 1 * d by unfold d; omega)
    rw [Int.add_mul_ediv_right g 1 (by omega)] at top
    change 2 * (g / d) + allowance n (g + 13 - 2 * (g / d)) ≤
        2 * (h / d) + allowance n (h + 13 - 2 * (h / d)) ∧
      2 * (h / d) + allowance n (h + 13 - 2 * (h / d)) ≤
        2 * (g / d) + allowance n (g + 13 - 2 * (g / d)) + 2
    by_cases e : g / d = h / d
    · have := ih (g := g + 13 - 2 * (g / d)) (h := h + 13 - 2 * (h / d))
        (by omega) (by omega)
      omega
    · have := ih (g := h + 13 - 2 * (h / d)) (h := g + 13 - 2 * (g / d))
        (by omega) (by omega)
      omega

theorem allowance_mono {n : Nat} {g h : Int} (le : g ≤ h) :
    allowance n g ≤ allowance n h := by
  by_cases e : g = h
  · rw [e]
    exact Int.le_refl _
  exact Int.le_trans (allowance_pair (n := n) (g := g) (h := g+1)
      (by omega) (by omega)).1 (allowance_mono (by omega))
termination_by (h-g).toNat
decreasing_by omega

theorem allowance_step {n : Nat} {g l : Int} (lt : l ≤ g / (28 + (n : Int))) :
    2 * l + allowance n (g + 13 - 2 * l) ≤ allowance (n+1) g := by
  by_cases e : l = g / (28 + (n : Int))
  · rw [e,allowance]
    exact Int.le_refl _
  have hi := allowance_step (n := n) (g := g) (l := l+1) (by omega)
  have bound := (allowance_pair (n := n) (g := g + 13 - 2 * (l+1))
    (h := g + 13 - 2 * l) (by omega) (by omega)).2
  omega
termination_by (g / (28 + (n : Int)) - l).toNat
decreasing_by omega

set_option maxHeartbeats 12000000 in
theorem allowance_bound {n : Nat} {g : Int} (nj : n ≤ 10) (lo : 0 ≤ g) (hi : g ≤ 215) :
    7 * (1336 - 4 * (ComparisonFloors.val ComparisonFloors.strong13 (67-(n+1)) : Int)
      - 36 * ((n : Int)+1) + 2 * allowance n g) ≤
    3 * (27+(n : Int)) + 16 * (18+8*(n : Int)) + 7*g - (if n ≤ 9 then 107 else 57) := by
  have scan : (List.range 11).all (fun i => (List.range 216).all fun b =>
      decide (7 * (1336 - 4 * (ComparisonFloors.val ComparisonFloors.strong13
        (67-(i+1)) : Int) - 36 * ((i : Int)+1) + 2 * allowance i b) ≤
        3 * (27+(i : Int)) + 16 * (18+8*(i : Int)) + 7*b -
          (if i ≤ 9 then 107 else 57))) = true := by
    decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp scan n
    (List.mem_range.mpr (by omega))) g.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg lo] at t

end Erdos151.Order67.Master
