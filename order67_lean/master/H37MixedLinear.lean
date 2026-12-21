import order67_lean.master.H37MixedBill

/-! Each strict or non-strict row is affine in the actual width.
Its values at the two endpoints suffice on the whole interval. -/
namespace Erdos151.Order67.Master.H37Mixed
open Five35 (Prices Row tags term)
variable {l w u z : Int} {top : Nat}

private def lhs (P : Prices) (k : Int) (top : Nat) (s : Row) (w : Int) : Int :=
  term (tilt P k w) s + value top w s

private theorem linear (P : Prices) (k : Int) (top : Nat) (s : Row) :
    ∃ c : Int, ∀ w, lhs P k top s w = lhs P k top s 0 + c*w := by
  refine ⟨(if 6 ≤ s.b ∧ s.d = s.b then k else 0) + (s.root:Int)*7,?_⟩
  intro x
  simp only [lhs,term,tilt,value,Int.mul_zero,Int.mul_sub,Int.add_mul,← Int.mul_assoc]
  by_cases h : 6 ≤ s.b
  · by_cases e : s.d = s.b
    · simp only [h,e,if_true,and_self]; omega
    simp only [h,e,if_true,if_false,and_false,Int.zero_mul]; omega
  simp only [h,if_false,false_and,Int.zero_mul]; omega

theorem line_check {P : Prices} {k : Int} {s : Row} (lo : l ≤ w) (hi : w ≤ u)
    (a : checkRow top (tilt P k l) l s = true) (b : checkRow top (tilt P k u) u s = true) :
    checkRow top (tilt P k w) w s = true := by
  simp only [checkRow,Bool.and_eq_true,decide_eq_true_eq] at a b ⊢
  refine ⟨a.1,?_⟩
  have left : lhs P k top s l ≤ 0 := a.2
  have right : lhs P k top s u ≤ 0 := b.2
  change lhs P k top s w ≤ 0
  obtain ⟨c,id⟩ := linear P k top s
  rw [id] at left right ⊢
  by_cases pos : 0 ≤ c
  · have := Int.mul_le_mul_of_nonneg_left hi pos
    omega
  have := Int.mul_le_mul_of_nonneg_left lo (show 0 ≤ -c by omega)
  rw [Int.neg_mul,Int.neg_mul] at this
  omega

theorem pos_check {P : Prices} {k : Int} (lo : l ≤ w) (hi : w ≤ u)
    (a : 0 < pos z P k l) (b : 0 < pos z P k u) : 0 < pos z P k w := by
  have line (x) : pos z P k x = pos z P k 0 + (36*k+(P.w:Int))*x := by
    simp only [pos,Int.mul_zero,Int.add_mul,←Int.mul_assoc,Int.mul_add]
    omega
  rw [line] at a b ⊢
  let c := 36*k+(P.w:Int)
  by_cases neg : 0 ≤ c
  · have := Int.mul_le_mul_of_nonneg_left lo neg
    unfold c at *
    omega
  have := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ -c by omega)
  rw [Int.neg_mul,Int.neg_mul] at this
  unfold c at *
  omega

end Erdos151.Order67.Master.H37Mixed
