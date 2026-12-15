import Order67G11TriplePrice
import Mathlib.Tactic.Linarith

/-! Local payment from two surpluses. The incoming term uses the
same units as the gain, so only their difference is available when
the incoming count is positive. -/
namespace Erdos151.Order67.G11.Triple

theorem pay_low_k (k a c rho R C ell D s i o g : Nat)
    (raw : ell + i ≤ R) (clip : ell + s + D + i ≤ C)
    (price : i ≠ 0 ∨ g ≠ 0 → rho ≤ a+c)
    (gain : g ≤ min (a+c-rho) (min (k*a) (6*rho)))
    (any : g ≠ 0 → ell + k ≤ R ∨ (ell + 1 ≤ R ∧ ell + s + D + 1 ≤ C) ∨ 6 ≤ o) :
    Int.ofNat (c*s) + Int.ofNat (rho*i) + Int.ofNat g ≤
      (a : Int)*((R : Int) - ell) + (c : Int)*((C : Int) - ell - D) + Int.ofNat (rho*o) := by
  have pay (n m : Nat) (hr : ell + n ≤ R) (hc : ell + s + D + m ≤ C)
      (h : rho*i + g ≤ a*n + c*m + rho*o) :
      Int.ofNat (c*s) + Int.ofNat (rho*i) + Int.ofNat g ≤
        (a : Int)*((R : Int) - ell) + (c : Int)*((C : Int) - ell - D) + Int.ofNat (rho*o) := by
    have r := Int.ofNat_le.mpr (Nat.mul_le_mul_left a hr)
    have p := Int.ofNat_le.mpr (Nat.mul_le_mul_left c hc)
    have h' := Int.ofNat_le.mpr h
    simp only [Int.ofNat_eq_natCast,Nat.cast_add,Nat.cast_mul] at r p h' ⊢
    linarith only [r,p,h']
  by_cases zero : i = 0
  · subst i
    simp only [add_zero] at raw clip
    by_cases free : g = 0
    · apply pay 0 0 (by omega) (by omega)
      simp [free]
    rcases any free with two|both|six
    · apply pay k 0 two (by omega)
      rw [Nat.mul_comm a k, mul_zero]
      simp only [zero_add]
      omega
    · apply pay 1 1 both.1 both.2
      simp only [mul_zero,zero_add,mul_one]
      omega
    · apply pay 0 0 (by omega) (by omega)
      have h := Nat.mul_le_mul_left rho six
      simp only [mul_zero,zero_add]
      rw [Nat.mul_comm rho 6] at h
      omega
  apply pay i i raw clip
  have h := Nat.mul_le_mul_right (i-1) (price (.inl zero))
  have e (n : Nat) : n * (i-1) + n = n*i := by
    rw [← Nat.mul_succ, show (i-1).succ = i by omega]
  rw [add_mul] at h
  have := price (.inl zero)
  have aa := e a
  have cc := e c
  have rr := e rho
  omega

theorem pay_low (a c rho R C ell D s i o g : Nat)
    (raw : ell + i ≤ R) (clip : ell + s + D + i ≤ C)
    (price : i ≠ 0 ∨ g ≠ 0 → rho ≤ a+c)
    (gain : g ≤ gainAt a c rho)
    (any : g ≠ 0 → ell + 2 ≤ R ∨ (ell + 1 ≤ R ∧ ell + s + D + 1 ≤ C) ∨ 6 ≤ o) :
    Int.ofNat (c*s) + Int.ofNat (rho*i) + Int.ofNat g ≤
      (a : Int)*((R : Int) - ell) + (c : Int)*((C : Int) - ell - D) + Int.ofNat (rho*o) :=
  pay_low_k 2 a c rho R C ell D s i o g raw clip price gain any

#print axioms pay_low_k
#print axioms pay_low
end Erdos151.Order67.G11.Triple
