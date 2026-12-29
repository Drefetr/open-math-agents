import Init

/-! Scalar steps in the rank-thirteen argument. Graph extraction, the small
triangle-free edge floors and the six local maxima are separate paper steps. -/
namespace Erdos151.RamseyRelative.Thirteen

/-- m=s+1. The first inequality comes from summing the exchange demands
from Z. The next one bounds duplication using the single assignments. -/
theorem eliminate {s a r bonus need excess deficit ndup bsingle mh h ell z p : Int}
    (exchange : need ≤ (2*s+4)*a + 2*s*ndup)
    (duplicate : 2*ndup = mh-a-bsingle)
    (single : h+ell-z ≤ bsingle+r+p)
    (gain : 2*p ≤ 3*bonus)
    (slack : 2*excess ≤ r)
    (sum : deficit = a+r+bonus)
    (nonneg : 0 ≤ bonus)
    (lo : 0 ≤ s) (hi : s ≤ 5) :
    need - s*mh + s*(h+ell-z) + 8*excess ≤ (s+4)*deficit := by
  have : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Use the two projections with N reduced to 72 in the increasing terms.
The variable u sums extra marked degrees and degree shortfalls on S. -/
theorem ceiling {n q e d u l k : Int}
    (support : 19 ≤ q) (floor : 16 ≤ e)
    (counts : 0 ≤ d ∧ 0 ≤ u ∧ 0 ≤ l)
    (mass : k = 5*q-e-u-l)
    (first : 64*n*q + 255*e + 12*d + 48*u ≤ 4748*q)
    (second : 4*n*q - 274*q + 11*e ≤ 2*k + 8*(n-q))
    (repeat30 : q = 30 → d ≥ 6*(k-3*(n-q))) :
    n ≤ 71 := by
  apply Classical.byContradiction
  intro high
  have sq := Int.mul_le_mul_of_nonneg_right (show 72 ≤ n by omega)
      (show 0 ≤ q by omega)
  have sq' := Int.mul_le_mul_of_nonneg_right (show 72 ≤ n by omega)
      (show 0 ≤ q-2 by omega)
  rw [Int.mul_assoc] at first second
  simp only [Int.mul_sub, Int.mul_comm n 2] at sq'
  have qq : q = 30 := by omega
  have nn : n = 72 := by
    subst q
    omega
  have := repeat30 qq
  omega

#print axioms eliminate
#print axioms ceiling
end Erdos151.RamseyRelative.Thirteen
