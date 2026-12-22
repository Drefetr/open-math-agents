import order67_lean.master.Cut31Bands

/-! The edge payments do not change with the width. Each vertex
inequality and the strict total inequality are affine functions of it. -/
namespace Erdos151.Order67.Master.Cut31.Sloped
variable {M : Int}
variable {l w u : Int}

private theorem sum_line (s : Row) (r : List Rate) (w : Int) :
    (r.map (vertex M w s)).sum =
      (r.map (vertex M 0 s)).sum + (r.map (fun i => (i.price:Int)*i.v)).sum*w := by
  induction r with
  | nil => simp
  | cons i r ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,Int.add_mul]
    simp only [vertex,Int.mul_add,Int.mul_sub,Int.mul_zero,← Int.mul_assoc]
    omega

private def lhs (M : Int) (P : Prices) (k : Int) (s : Cell) (w : Int) : Int :=
  term (shift (tilt P k w) (s.rates.map (vertex M w s.base)).sum) s.base + value w s.base

private theorem linear (P : Prices) (k : Int) (s : Cell) :
    ∃ c : Int, ∀ w, lhs M P k s w = lhs M P k s 0 + c*w := by
  refine ⟨(if 6 ≤ s.base.b ∧ s.base.d = s.base.b then k else 0) +
      (s.rates.map (fun i => (i.price:Int)*i.v)).sum + s.base.root,?_⟩
  intro x
  unfold lhs
  rw [sum_line (M := M) _ _ x]
  simp only [term,shift,tilt,value,Int.mul_zero,Int.mul_sub,Int.add_mul]
  by_cases h : 6 ≤ s.base.b
  · by_cases e : s.base.d = s.base.b
    · simp only [h,e,if_true,and_self]; omega
    simp only [h,e,if_true,if_false,and_false,Int.zero_mul]; omega
  simp only [h,if_false,false_and,Int.zero_mul]; omega

theorem line_check {P : Prices} {k : Int} {s : Cell} (lo : l ≤ w) (hi : w ≤ u)
    (a : checkOne M (tilt P k l) l s = true) (b : checkOne M (tilt P k u) u s = true) :
    checkOne M (tilt P k w) w s = true := by
  simp only [checkOne,checkRow,Bool.and_eq_true,decide_eq_true_eq] at a b ⊢
  refine ⟨a.1,a.2.1,?_⟩
  have left : lhs M P k s l ≤ 0 := a.2.2
  have right : lhs M P k s u ≤ 0 := b.2.2
  change lhs M P k s w ≤ 0
  obtain ⟨c,id⟩ := linear (M := M) P k s
  rw [id] at left right ⊢
  by_cases pos : 0 ≤ c
  · have := Int.mul_le_mul_of_nonneg_left hi pos
    omega
  have := Int.mul_le_mul_of_nonneg_left lo (show 0 ≤ -c by omega)
  rw [Int.neg_mul,Int.neg_mul] at this
  omega

private theorem pos_check {P : Prices} {k : Int} (lo : l ≤ w) (hi : w ≤ u)
    (a : 0 < pos M P k l) (b : 0 < pos M P k u) : 0 < pos M P k w := by
  have line (x) : pos M P k x = pos M P k 0 + (35*k+(P.w:Int))*x := by
    simp only [pos,Int.mul_zero,Int.add_mul,←Int.mul_assoc,Int.mul_add]
    omega
  rw [line] at a b ⊢
  let c := 35*k+(P.w:Int)
  by_cases neg : 0 ≤ c
  · have := Int.mul_le_mul_of_nonneg_left lo neg
    unfold c at *
    omega
  have := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ -c by omega)
  rw [Int.neg_mul,Int.neg_mul] at this
  unfold c at *
  omega

theorem Band.at_width (b : Band M l u) (lo : l ≤ w) (hi : w ≤ u) : Accepts M w w := by
  obtain ⟨P,k,cells,ok,pairs⟩ := b
  simp only [cellsOk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨lp,up⟩,dom⟩,a⟩,b⟩ := ok
  refine ⟨tilt P k w,cells,?_⟩
  have pos := pos_check (P := P) (k := k) lo hi lp up
  have right : cells.all (checkOne M (tilt P k w) w) = true :=
    List.all_eq_true.mpr fun s hs =>
      line_check (P := P) (s := s) (k := k) lo hi (a s hs) (b s hs)
  unfold pairOk at pairs
  unfold valid
  rw [right,pairs,dom]
  change (decide (0 < Sloped.pos M P k w) && true && true && true) = true
  rw [decide_eq_true pos]
  rfl

end Erdos151.Order67.Master.Cut31.Sloped
