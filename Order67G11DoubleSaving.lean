import Mathlib.Tactic.Linarith
import Order67G11DoublePrice

/-! Compare the extra raw charge to the part of the rate still available
after the global heavy-vertex correction. A missed outsider can only
arise at a pure vertex of degree ten. -/
namespace Erdos151.Order67.G11.Double
open G12 Band

def increase (d b : Nat) : Nat := if d = 13 ∧ 10 ≤ b then 4 else 0

theorem raw_le_maxPrice (L : Band.System) {i n : Nat} (h : i ≤ n) :
    (L.rates false 1 10 i).q.raw ≤ maxPrice L n := by
  induction n with
  | zero => rw [show i = 0 by omega]; exact le_rfl
  | succ n ih =>
    rw [maxPrice]
    by_cases eq : i = n+1
    · rw [eq]; exact le_max_left _ _
    exact (ih (by omega)).trans (le_max_right _ _)

theorem pay (K : Nat) (L : Band.System) (p : Rate) (d b t m y : Nat)
    (fee : heavyFee L b ≤ p.q.raw)
    (enough : (rates K).raw d b t + increase d b ≤ y + 4*m)
    (pure : m ≠ 0 → d = 10 ∧ b = 10 ∧ p.q.raw ≤ credit L) :
    (heavyFee L b : Int) * ((y : Int) - strongContactFloorAt 67 13 d b) + saving L p d b ≤
      (p.q.raw : Int) * ((y : Int) - (rates K).raw d b t) + Int.ofNat (credit L * (4*m)) := by
  by_cases zero : m = 0
  · subst m
    have nonneg : (0 : Int) ≤ (y : Int) - (rates K).raw d b t - increase d b := by omega
    have mul := mul_nonneg (show (0 : Int) ≤ (p.q.raw : Int) - heavyFee L b by omega) nonneg
    have same : (heavyFee L b : Int) * (rates K).raw d b t =
        (heavyFee L b : Int) * strongContactFloorAt 67 13 d b := by
      by_cases g : d = 10 ∧ b = 10
      · simp [heavyFee,g.2]
      · simp [rates,TwentyFive.Budget.raw,g]
    have eq : saving L p d b =
        (increase d b : Int) * ((p.q.raw : Int) - heavyFee L b) := by
      unfold saving increase
      split <;> simp
    rw [eq]
    simp only [mul_zero,Int.ofNat_eq_natCast,Nat.cast_zero,add_zero]
    linarith only [mul,same]
  obtain ⟨rfl,rfl,le⟩ := pure zero
  have h : (0 : Int) ≤ (y : Int) - (rates K).raw 10 10 t + 4*m := by omega
  have a := mul_nonneg (Int.natCast_nonneg p.q.raw) h
  have c := Int.ofNat_le.mpr (Nat.mul_le_mul_right (4*m) le)
  simp only [heavyFee,saving,show ¬ (11 : Nat) ≤ 10 by decide,show (10 : Nat) ≠ 13 by decide,
    false_and,if_false,Int.ofNat_eq_natCast,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_zero,
    zero_mul,add_zero] at c ⊢
  linarith only [a,c]

#print axioms pay
end Erdos151.Order67.G11.Double
