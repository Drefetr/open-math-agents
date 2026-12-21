import order67_lean.master.Wide36Bill

/-! The edge payments do not change with the width. Each vertex
inequality and the strict total inequality are affine functions of it. -/
namespace Erdos151.Order67.Master.Wide36
open Five36 (Prices Row)
open Five36.Sloped (Cell Rate shift)
variable {ia m : Nat} {δ : Int} {l w u : Int}

private theorem sum_line (ia m : Nat) (s : Row) (r : List Rate) (w : Int) :
    (r.map (vertex ia m w s)).sum =
      (r.map (vertex ia m 0 s)).sum + (r.map (fun i => (i.price:Int)*i.v)).sum*w := by
  induction r with
  | nil => simp
  | cons i r ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,Int.add_mul]
    simp only [vertex,Int.mul_add,Int.mul_sub,Int.mul_zero,← Int.mul_assoc]
    omega

private def lhs (ia m : Nat) (δ : Int) (P : Prices) (k : Int) (s : Cell) (w : Int) : Int :=
  term (shift (tilt P k w) (s.rates.map (vertex ia m w s.base)).sum) δ s.base + value ia m w s.base

private theorem linear (P : Prices) (k : Int) (s : Cell) :
    ∃ c : Int, ∀ w, lhs ia m δ P k s w = lhs ia m δ P k s 0 + c*w := by
  refine ⟨(if 6 ≤ s.base.b ∧ s.base.d = s.base.b then k else 0) +
      (s.rates.map (fun i => (i.price:Int)*i.v)).sum + s.base.root,?_⟩
  intro x
  unfold lhs
  rw [sum_line ia m _ _ x]
  simp only [term,shift,tilt,value,Int.mul_zero,Int.mul_sub,Int.add_mul]
  by_cases h : 6 ≤ s.base.b
  · by_cases e : s.base.d = s.base.b
    · simp only [h,e,if_true,and_self]; omega
    simp only [h,e,if_true,if_false,and_false,Int.zero_mul]; omega
  simp only [h,if_false,false_and,Int.zero_mul]; split <;> omega

theorem line_check {P : Prices} {k : Int} {s : Cell} (lo : l ≤ w) (hi : w ≤ u)
    (a : checkOne ia m (tilt P k l) δ l s = true) (b : checkOne ia m (tilt P k u) δ u s = true) :
    checkOne ia m (tilt P k w) δ w s = true := by
  simp only [checkOne,checkRow,Bool.and_eq_true,decide_eq_true_eq] at a b ⊢
  refine ⟨a.1,a.2.1,?_⟩
  have left : lhs ia m δ P k s l ≤ 0 := a.2.2
  have right : lhs ia m δ P k s u ≤ 0 := b.2.2
  change lhs ia m δ P k s w ≤ 0
  obtain ⟨c,id⟩ := linear (ia := ia) (m := m) (δ := δ) P k s
  rw [id] at left right ⊢
  by_cases pos : 0 ≤ c
  · have := Int.mul_le_mul_of_nonneg_left hi pos
    omega
  have := Int.mul_le_mul_of_nonneg_left lo (show 0 ≤ -c by omega)
  rw [Int.neg_mul,Int.neg_mul] at this
  omega

theorem pos_check {P : Prices} {k : Int} (lo : l ≤ w) (hi : w ≤ u)
    (a : 0 < pos ia m P δ k l) (b : 0 < pos ia m P δ k u) : 0 < pos ia m P δ k w := by
  have line (x) : pos ia m P δ k x = pos ia m P δ k 0 + ((36-(m:Int))*k+(P.w:Int))*x := by
    simp only [pos,Int.mul_zero,Int.add_mul,←Int.mul_assoc,Int.mul_add]
    omega
  rw [line] at a b ⊢
  let c := (36-(m:Int))*k+(P.w:Int)
  by_cases neg : 0 ≤ c
  · have := Int.mul_le_mul_of_nonneg_left lo neg
    unfold c at *
    omega
  have := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ -c by omega)
  rw [Int.neg_mul,Int.neg_mul] at this
  unfold c at *
  omega

end Erdos151.Order67.Master.Wide36
