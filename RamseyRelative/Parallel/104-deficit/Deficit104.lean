import Init

/-! Arithmetic of the common rows. The graph-to-inequality steps are paper
lemmas. These theorems use integer variables and no external libraries. -/
namespace Erdos151.RamseyRelative.Deficit104

theorem group_total {n d u w r ds : Int}
    (lo : 5 ≤ d) (cap : n ≤ 9) (star : 2 ≤ u) (parallel : d ≤ w)
    (neighbors : ds ≤ n) (others : 2*n-d-ds ≤ 2*r) :
    n ≤ u+w+r := by omega

theorem coarse {q n e : Int}
    (q0 : 19 ≤ q) (floor : 16 ≤ e)
    (outer : q*(n-q) ≤ 45*q-10*e)
    (cost : 8*n*q+42*e ≤ 512*q)
    (joint : 4*q*q+28*n*q+108*e ≤ 1880*q)
    (high : 60 ≤ n) :
    n = 60 ∧ 23 ≤ q ∧ q ≤ 38 := by
  have pos : 0 ≤ q := by omega
  have hn := Int.mul_le_mul_of_nonneg_right high pos
  have k : 23 ≤ q := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_le_mul_of_nonneg_right (show 0 ≤ (n-q)-38 by omega) pos
    rw [Int.mul_comm q (n-q)] at outer
    simp only [Int.sub_mul, Int.zero_mul] at this outer
    omega
  rw [Int.mul_assoc 8] at cost
  rw [Int.mul_assoc 4, Int.mul_assoc 28] at joint
  have cut : n = 60 := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_le_mul_of_nonneg_right (show 61 ≤ n by omega) pos
    have sq := Int.mul_nonneg (show 0 ≤ q-28 by omega) (show 0 ≤ q-15 by omega)
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm q 15] at sq
    omega
  have hi : q ≤ 38 := by
    apply Classical.byContradiction
    intro h
    have sq := Int.mul_nonneg (show 0 ≤ q-39 by omega) (show 0 ≤ q-11 by omega)
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_comm q 11] at sq
    omega
  exact ⟨cut,k,hi⟩

/-- 'i' includes the special row savings, excluding the reserve of
13−t on each full outside vertex with one bare contact into the support. -/
def Residue (q e g l h a p i x t : Int) : Prop :=
  let den := if 9 ≤ 9*(t+1)-q then 9 else 9*(t+1)-q
  4*den*x + 42*e + (if 0 < g then 1 else 0) ≤ 32*q ∧
  a+p ≥ 15*(e/2)-2*q + 2*g + 3*l ∧
  a ≤ t*h + x ∧
  (2*q-28-11*t)*h + t*a + i + (13-t)*p ≤ 6*l + (11-t)*x ∧
  (q = 23 → h-x ≤ i ∧ (g = 0 → 2*(h-x) ≤ i)) ∧
  (q = 28 → g ≤ 3 → h-x ≤ i) ∧
  (q = 33 → g ≤ 3 → 4*h-a ≤ 3*i)

set_option maxHeartbeats 4000000
theorem no_sixty {q e g l h a p i x : Int}
    (range : 23 ≤ q ∧ q ≤ 38)
    (floor : 16 ≤ e) (even : e = 2*(e/2))
    (small : q ≤ 27 → 2*q < 3*e)
    (counts : 0 ≤ g ∧ 0 ≤ l ∧ 0 ≤ h ∧ 0 ≤ a ∧ 0 ≤ p ∧ 0 ≤ i ∧ 0 ≤ x)
    (space : h ≤ 60-q)
    (rows : Residue q e g l h a p i x
        (if q ≤ 26 then 2 else if q ≤ 32 then 3 else 4)) : False := by
  have choices : q=23 ∨ q=24 ∨ q=25 ∨ q=26 ∨ q=27 ∨ q=28 ∨ q=29 ∨ q=30 ∨
      q=31 ∨ q=32 ∨ q=33 ∨ q=34 ∨ q=35 ∨ q=36 ∨ q=37 ∨ q=38 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [Residue] at rows <;> split at rows <;> omega)

#print axioms group_total
#print axioms coarse
#print axioms no_sixty
end Erdos151.RamseyRelative.Deficit104
