import PriceHost19A
import PriceHost19B
import PriceHost19C
import PriceInterpolation19
import PriceTable19

/-!
# Order 134 arithmetic gate
The input inequalities correspond to the adaptive walk, the pre-existing
direct cut estimate and the two mixed comparison prices. No graph structure
is used after those estimates.
-/
namespace Erdos151.Cap18
open GeneralLower.PaidDeletion.DirectBand Q19
set_option maxHeartbeats 3000000

private theorem family_valid (i : Nat) : (family i).valid = true := by
  cases i; exact block0_valid
  rename_i i; cases i; exact block1_valid
  rename_i i; cases i; exact block2_valid
  rename_i i; cases i; exact block3_valid
  rename_i i; cases i; exact block4_valid
  rename_i i; cases i; exact block5_valid
  rename_i i; cases i; exact block6_valid
  rename_i i; cases i; exact block7_valid
  rename_i i; cases i; exact block8_valid
  rename_i i; cases i; exact block9_valid
  rename_i i; cases i; exact block10_valid
  rename_i i; cases i; exact block11_valid
  rename_i i; cases i; exact block12_valid
  rename_i i; cases i; exact block13_valid
  rename_i i; cases i; exact block14_valid
  rename_i i; cases i; exact block15_valid
  rename_i i; cases i; exact block16_valid
  rename_i i; cases i; exact block17_valid
  rename_i i; cases i; exact block18_valid
  rename_i i; cases i; exact block19_valid
  rename_i i; cases i; exact block20_valid
  exact block21_valid

private theorem contradict {s k : Nat} {W M E P : Int} {p : Block}
    (ok : p.valid = true) (closed : p.closes s k = true)
    (en : 16+8*(k:Int) ≤ E)
    (pay : payment19 s k ≤ ((k:Int)+19)*P + 2*(k+1:Int)*M + 36*E)
    (host : ∀ q : WalkPrice, q.valid 18 134 bill18 = true → q.lo ≤ s →
      q.width*W + q.reserve*M + q.roots*(3*(16+8*(k:Int))) + q.energy*E ≤
        134*q.ic+(q.ac-q.ic)*(s:Int))
    (term : ∀ r t : Int, 0 ≤ r → 0 ≤ t →
      2*((134-(s:Int))*tangent (133-k) r+
        ((s:Int)-((k:Int)+1))*tangent (133-k) (r+2*t))+
        (r+t)*P-t*(56*(s:Int)-16*((k:Int)+1)) ≤ r*W-2*t*E) : False := by
  dsimp only [Block.closes] at closed
  obtain ⟨il,iu,gap⟩ := of_decide_eq_true closed
  have valid := Block.line_valid ok
  have upper := host (p.line.atSize s k) (Line.atSize_valid valid s k il iu) le_rfl
  dsimp only [Line.atSize] at upper
  have pos : 0 ≤ (k:Int)+19 := by omega
  have energy := mul_le_mul_of_nonneg_left en (mul_nonneg pos (show 0 ≤ p.line.v from Int.natCast_nonneg _))
  have scaleR : p.line.r = 1000*(p.r : Int) := rfl
  have scaleT : p.line.t = 1000*(p.t : Int) := rfl
  rw [scaleR,scaleT] at upper gap
  by_cases cheap : p.r+p.t = 0
  · rw [if_pos cheap] at gap
    rw [show p.r = 0 by omega,show p.t = 0 by omega,Nat.cast_zero] at upper
    linarith only [upper,energy,gap]
  · rw [if_neg cheap,tangent19_eq,tangent19_eq] at gap
    have priced := mul_le_mul_of_nonneg_left
      (term p.r p.t (Int.natCast_nonneg _) (Int.natCast_nonneg _)) pos
    have paid := mul_le_mul_of_nonneg_left pay
      (show 0 ≤ (p.r:Int)+p.t by omega)
    linarith only [upper,energy,gap,priced,paid]

/-- Excludes every possible initial support and adaptive walk length. -/
theorem terminal_close19 {s k : Nat} {W M E P : Int}
    (lo : 19+k ≤ s) (hi : s ≤ 134)
    (en : 16+8*(k:Int) ≤ E)
    (pay : payment19 s k ≤ ((k:Int)+19)*P + 2*(k+1:Int)*M + 36*E)
    (host : ∀ q : WalkPrice, q.valid 18 134 bill18 = true → q.lo ≤ s →
      q.width*W + q.reserve*M + q.roots*(3*(16+8*(k:Int))) + q.energy*E ≤
        134*q.ic+(q.ac-q.ic)*(s:Int))
    (term : ∀ r t : Int, 0 ≤ r → 0 ≤ t →
      2*((134-(s:Int))*tangent (133-k) r+
        ((s:Int)-((k:Int)+1))*tangent (133-k) (r+2*t))+
        (r+t)*P-t*(56*(s:Int)-16*((k:Int)+1)) ≤ r*W-2*t*E) : False := by
  have ok : (assignment s k).valid = true := family_valid _
  exact contradict ok (cell_checked s k (by omega) hi) en pay host term

#print axioms terminal_close19
end Erdos151.Cap18
