import Order67G11TripleAccount
import Order67G11TriplePrice

/-! Reserve the correction at heavy vertices first. A stronger
bound on raw supply then saves the remaining price per unit. -/
namespace Erdos151.Order67.G11.Triple
open G12 Band
open Double (rates credit)

def increase (d b : Nat) : Nat := if d = 13 ∧ 9 ≤ b then 4 else 0

def rawSaving (L : Band.System) (p : Rate) (b extra : Nat) : Int :=
  (extra : Int) * ((p.q.raw : Int) - heavyFee L b)

theorem pay_high (L : Band.System) (p : Rate) (d b t m y extra : Nat)
    (fee : heavyFee L b ≤ p.q.raw)
    (enough : (rates 26).raw d b t + increase d b + extra ≤ y + 4*m)
    (pure : m ≠ 0 → d = 10 ∧ b = 10 ∧ p.q.raw ≤ credit L) :
    (heavyFee L b : Int) * ((y : Int) - strongContactFloorAt 67 13 d b) + saving L p d b +
        rawSaving L p b extra ≤
      (p.q.raw : Int) * ((y : Int) - (rates 26).raw d b t) + Int.ofNat (credit L * (4*m)) := by
  by_cases zero : m = 0
  · subst m
    have nonneg : (0 : Int) ≤ (y : Int) - (rates 26).raw d b t - increase d b - extra := by omega
    have mul := mul_nonneg (show (0 : Int) ≤ (p.q.raw : Int) - heavyFee L b by omega) nonneg
    have same : (heavyFee L b : Int) * (rates 26).raw d b t =
        (heavyFee L b : Int) * strongContactFloorAt 67 13 d b := by
      by_cases g : d = 10 ∧ b = 10
      · simp [heavyFee,g.2]
      · simp [rates,TwentyFive.Budget.raw,g]
    have eq : saving L p d b =
        (increase d b : Int) * ((p.q.raw : Int) - heavyFee L b) := by
      unfold saving increase
      split <;> simp
    rw [eq,rawSaving]
    simp only [mul_zero,Int.ofNat_eq_natCast,Nat.cast_zero,add_zero]
    linarith only [mul,same]
  obtain ⟨rfl,rfl,le⟩ := pure zero
  have h : (0 : Int) ≤ (y : Int) - (rates 26).raw 10 10 t - extra + 4*m := by omega
  have a := mul_nonneg (Int.natCast_nonneg p.q.raw) h
  have c := Int.ofNat_le.mpr (Nat.mul_le_mul_right (4*m) le)
  simp only [rawSaving,heavyFee,saving,show ¬ (11 : Nat) ≤ 10 by decide,show (10 : Nat) ≠ 13 by decide,
    false_and,if_false,Int.ofNat_eq_natCast,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,
    zero_mul,add_zero,sub_zero] at c ⊢
  linarith only [a,c]

#print axioms pay_high
end Erdos151.Order67.G11.Triple
