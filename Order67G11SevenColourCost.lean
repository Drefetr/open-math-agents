import Order67G11SevenColourScan
import Order67G11Flow

/-! Price the degree correction in the signed colourable population. -/
namespace Erdos151.Order67.G11.Seven.Colour
open Finset SimpleGraph G12 Generalisation12.Luna G11Core Frontier.Transfer
open scoped Classical

theorem width_bound (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (T : TwentyFive.Colour.Offer) (width : T.width = 10 * unit T)
    (bound : 3*(12895 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ 10*Flow.afterLeaves X) :
    (unit T : Int)*38685 + (unit T : Int)*3*(∑ v, (psi (G.degree v) (bareDegree G v) : Int)) ≤
      (T.width : Int) * ∑ v, (3*((G.degree v : Int) + bareDegree G v) -
        leafBonus (G.degree v) (bareDegree G v) (X v).I.card) := by
  have after : (Flow.afterLeaves X : Int) =
      ∑ v, (3*((G.degree v : Int) + bareDegree G v) -
        leafBonus (G.degree v) (bareDegree G v) (X v).I.card) := by
    rw [Flow.afterLeaves_sum,Nat.cast_sum]
    refine sum_congr rfl ?_
    intro v _
    rw [Nat.cast_sub (by unfold leafBonus starBonus; split <;> split <;> omega)]
    push_cast
    rfl
  have h := Int.ofNat_le.mpr (Nat.mul_le_mul_left (unit T) bound)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_sum,Nat.cast_ofNat] at h
  rw [← after,width,Nat.cast_mul,Nat.cast_ofNat]
  linear_combination h

#print axioms width_bound
end Erdos151.Order67.G11.Seven.Colour
