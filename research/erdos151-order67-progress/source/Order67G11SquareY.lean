import Order67G11SquareData
import Order67G11BandPoint
import Order67G11PairLoss

/-! The integer count above eleven improves the endpoint of the
linear combination of count and square weights. -/
namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

noncomputable def Y (G : SimpleGraph (Fin 67)) : Nat :=
  ∑ y ∈ highSet G, chi (bareDegree G y)

private def q (b : Nat) := b - 11

theorem y_bounds (hc : Erdos151.Order67.highCount G = 26) (hb : ∀ v, bareDegree G v ≤ 13) :
    let X := (Band.heavySet G).card
    Y G ≤ 26 + 3*X ∧ 5*Y G + 11*X ≤ 78 + 2 * Pair.total G .square ∧
      (X = 4 → Pair.total G .square ≤ 66 → Y G ≤ 32) := by
  let H := highSet G
  let A := fun v => if v ∈ Band.heavySet G then 1 else 0
  let U := fun v => q (bareDegree G v)
  have one (v : Fin 67) :
      chi (bareDegree G v) + A v ≤ 1 + 2*U v ∧
      U v ≤ 2*A v ∧
      chi (bareDegree G v) + 3*U v + 4*A v ≤ Pair.Shape.square.weight (bareDegree G v) := by
    have chk : ∀ b : Fin 14, let a := if 11 ≤ b.val then 1 else 0
        chi b.val + a ≤ 1 + 2*q b.val ∧ q b.val ≤ 2*a ∧
        chi b.val + 3*q b.val + 4*a ≤ Pair.Shape.square.weight b.val := by decide +kernel
    simpa only [A,U,Band.heavySet,mem_filter,mem_univ,true_and] using
      chk ⟨bareDegree G v,Nat.lt_succ_of_le (hb v)⟩
  have card : H.card = 26 := hc
  have size : (∑ v ∈ H, A v) = (Band.heavySet G).card := by
    unfold A
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (Band.heavy_subset G),
      sum_const,smul_eq_mul,mul_one]
  have count := sum_le_sum (s:=H) fun v _ => (one v).1
  have top := sum_le_sum (s:=H) fun v _ => (one v).2.1
  have square := sum_le_sum (s:=H) fun v _ => (one v).2.2
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,mul_one,card,size] at count top square
  dsimp only
  unfold Y Pair.total
  unfold H at count top square
  omega

theorem y_limit (hc : Erdos151.Order67.highCount G = 26)
    (x4 : (Band.heavySet G).card = 4) (hb : ∀ v, bareDegree G v ≤ 13) :
    Y G ≤ 38 ∧ (Pair.total G .square ≤ 66 → Y G ≤ 32) := by
  have := y_bounds hc hb
  omega

#print axioms y_limit
end Erdos151.Order67.G11.Frontier.Transfer
