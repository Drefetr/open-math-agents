import AdaptiveCap
import Payment19

namespace Erdos151.Cap18

private theorem branch19 (b : Int) (s k : Nat) (hb : b = 16 ∨ b = 24) :
    Adaptive.branch 18 19 16 b s k = branchPay19 b s k := by
  induction k generalizing s with
  | zero =>
    rw [Adaptive.branch, branchPay19]
    rcases hb with rfl | rfl <;> norm_num
  | succ k ih =>
    rw [Adaptive.branch, branchPay19, ih]
    norm_num
    rw [show (k:Int)+1+19 = k+20 by omega]

theorem payment_eq (s k : Nat) :
    Adaptive.payment 18 19 16 s k = payment19 s k := by
  unfold Adaptive.payment payment19 Adaptive.loss
  rw [branch19 _ _ _ (by decide),branch19 _ _ _ (by decide)]
  norm_num
  ring_nf
  simp

end Erdos151.Cap18

/-! Identify the finite evaluator used in PriceTable19 with the general
recurrence at C = 18, q = 19, β = 16. -/
namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical
variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- The strengthened payment bound uses only two intrinsic witness floors. -/
theorem adaptive_walk19 (h4 : G.CliqueFree 4) (cap : graphCap G 18)
    (sz : OrderFloor G 19) (fl : ∀ Q, Witness G Q → 16 ≤ exc Q) (bad : ¬ Colourable G) :
    ∃ k S p a, Walk G (k+1) S p a ∧ GraphColourable (restrict (markedGraph G) S) ∧
      19+k ≤ supportSize G ∧ 16+8*(k:Int) ≤ exc (J G) ∧
      Erdos151.Cap18.payment19 (supportSize G) k ≤ ((k:Int)+19)*p +
        2*(k+1:Int)*reserve 18 G univ + 36*exc (J G) := by
  have h := Erdos151.Adaptive.adaptive_walk (by decide : 2 ≤ 19) (by decide : 8 ≤ 18)
    (by decide : (8:Int) ≤ 16) h4 cap sz fl bad
  simpa only [Erdos151.Cap18.payment_eq, Nat.cast_ofNat, show (2:Int)*((19:Int)-1) = 36 by decide] using h

#print axioms adaptive_walk19

end Erdos151.GeneralLower.PaidDeletion.DirectBand
