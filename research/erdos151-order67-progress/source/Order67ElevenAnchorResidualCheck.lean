import Order67ElevenAnchorReplayBoolean

/-! Residual-only replacement test: every safe selection has size at most two. -/

namespace Erdos151.Order67

open Finset

/-- No retained anchor blocks an edge of the residual selection. -/
def elevenResidualBlockedCheck {z : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (D : Finset (Fin z)) : Bool :=
  elevenAllFin 11 fun b => elevenAllFin z fun i => elevenAllFin z fun j =>
    decide (i ∈ D → j ∈ D → (rows i).testBit j.val = true → ¬
      ((anchor b).testBit i.val = true ∧ (anchor b).testBit j.val = true))

theorem eleven_residual_blocked_check_iff {z : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (D : Finset (Fin z)) :
    elevenResidualBlockedCheck rows anchor D = true ↔
      ∀ b : Fin 11, ∀ i ∈ D, ∀ j ∈ D, (rows i).testBit j.val = true → ¬
        ((anchor b).testBit i.val = true ∧ (anchor b).testBit j.val = true) := by
  simp only [elevenResidualBlockedCheck, eleven_all_fin_iff, decide_eq_true_eq]
  aesop

def elevenResidualReplacementCheck {z : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) : Bool :=
  elevenAllFin (2 ^ z) fun d =>
    let D := maskFinset (n := z) d.val
    if elevenLocalTriangleCheck rows D &&
        elevenLocalWitnessCheck rows anchor (fun t : Fin 0 => nomatch t) D &&
        elevenResidualBlockedCheck rows anchor D then
      decide (D.card ≤ 2)
    else true

end Erdos151.Order67
