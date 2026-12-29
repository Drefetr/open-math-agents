import Cut77

/-! The numerical implications used in Round 7. The finite graph examples
and the combinatorial extraction of rows are explicit inputs where needed. -/
namespace Erdos151.RamseyRelative.Gap.Round94
open Erdos151.RamseyRelative.Triple

theorem seven_gain {C : Nat} (hc : 14 ≤ C) (seed : 27 ≤ M 7) :
    M (C-7) + 35 ≤ M C := by
  have h := two_block (p:=7) (q:=C-7) (by omega) (by omega) (by omega)
  rw [show 7+(C-7)=C by omega] at h
  omega

theorem six_gain {C : Nat} (hc : 12 ≤ C) (seed : 22 ≤ M 6) :
    M (C-6) + 29 ≤ M C := by
  have h := two_block (p:=6) (q:=C-6) (by omega) (by omega) (by omega)
  rw [show 6+(C-6)=C by omega] at h
  omega

/-- Combining the small rank deficits with the weight of one leaf. -/
def charge (w : Nat) : Nat := 12*w - (w-3) - (w-4) - (w-7)

theorem leaf_charge (w a d : Nat) (lo : 9 ≤ a)
    (r9 : a = 9 → 14 ≤ d) (r10 : a = 10 → 7 ≤ d) (r11 : a = 11 → 3 ≤ d) :
    charge w ≤ w*a+d := by
  unfold charge
  by_cases h : 12 ≤ a
  · have hmul := Nat.mul_le_mul_left w h
    omega
  have : a = 9 ∨ a = 10 ∨ a = 11 := by omega
  rcases this with rfl | rfl | rfl <;> omega

/-- The shifted inequality from the anchor count at degree at most eight. -/
theorem high_degree {p : Nat} (hp : 12 ≤ p) (seed : 58 ≤ M 12)
    (secant : (p-1)*(p-2) + 16*(M p-p-1) ≤ 72*(p-1)+14) : False := by
  have growth := iterated_thirteen (q:=12) (by decide) (p-12)
  rw [show 12+(p-12)=p by omega] at growth
  have hprod : (p-1)*(p-2) + 3*p = p*p + 2 := by
    have id : ((p-2)+1)*((p-2)+0)+3*((p-2)+2) =
        ((p-2)+2)*((p-2)+2)+2 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_zero, Nat.one_mul]
      omega
    rw [show p-2+1=p-1 by omega, Nat.add_zero, show p-2+2=p by omega] at id
    exact id
  have low : 27*p ≤ p*p+182 := by
    by_cases h : 14 ≤ p
    · have hm := Nat.mul_le_mul_right (p-13) h
      have sq := Nat.mul_le_mul_right p (show 13 ≤ p by omega)
      rw [Nat.mul_sub 14 p 13, Nat.mul_sub p p 13] at hm
      omega
    · have hm := Nat.mul_le_mul_right (14-p) (show p ≤ 13 by omega)
      have sq := Nat.mul_le_mul_right p (show p ≤ 14 by omega)
      rw [Nat.mul_sub p 14 p, Nat.mul_sub 13 14 p] at hm
      omega
  omega

#check seven_gain
#print axioms seven_gain
#check six_gain
#print axioms six_gain
#check leaf_charge
#print axioms leaf_charge
#check high_degree
#print axioms high_degree

end Erdos151.RamseyRelative.Gap.Round94
