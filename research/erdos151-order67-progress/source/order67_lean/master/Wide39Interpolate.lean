import order67_lean.master.Wide39Trim

/-! For a cut with at least eight mixed highs the debit grows by two
per additional mixed high. The price inequalities are affine along
this line, so the two extreme counts suffice. -/
namespace Erdos151.Order67.Master.Wide39
open Five36 (Prices Row)
open Five36.Sloped (Cell Rate shift)
open Wide36 (tilt)
open Wide37 (term)

variable {a m c cap : Nat} {b : Nat → Int → Nat} {l w u k : Int} {P : Prices}

private def step (i : Rate) : Int :=
  (i.price:Int) * ((i.u-i.v)*21-(i.u-i.v)*2-2*i.a+2*i.b)

private theorem change_vertex (m : Nat) (s : Row) (i : Rate) :
    vertex m (26+2*(m:Int)) w s i = vertex 0 26 w s i + step i * (m:Int) := by
  unfold step vertex
  rw [Int.mul_assoc (i.price:Int),← Int.mul_add]
  simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero,Int.mul_sub,Int.mul_add,
    Int.add_mul,Int.sub_mul,Int.mul_comm (m:Int) i.a,Int.mul_comm (m:Int) i.b,
    Int.mul_assoc]
  omega

private theorem change_sum (m : Nat) (s : Row) (rs : List Rate) :
    (rs.map (vertex m (26+2*(m:Int)) w s)).sum =
      (rs.map (vertex 0 26 w s)).sum + (rs.map step).sum * (m:Int) := by
  induction rs with
  | nil => simp
  | cons i rs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [change_vertex,ih,Int.add_mul]
    omega

private theorem span_le {d e : Int} (lo : a ≤ m) (hi : m ≤ c)
    (left : d + e*a ≤ 0) (right : d + e*c ≤ 0) :
    d + e*m ≤ 0 := by
  by_cases pos : 0 ≤ e
  · have := Int.mul_le_mul_of_nonneg_left (show (m:Int) ≤ c by omega) pos
    omega
  have := Int.mul_le_mul_of_nonneg_left (show (a:Int) ≤ m by omega) (show 0 ≤ -e by omega)
  rw [Int.neg_mul,Int.neg_mul] at this
  omega

private theorem between {s : Cell} (lo : a ≤ m) (hi : m ≤ c)
    (left : checkOne 0 a (26+2*(a:Int)) cap b P w s = true)
    (right : checkOne 0 c (26+2*(c:Int)) cap b P w s = true) :
    checkOne 0 m (26+2*(m:Int)) cap b P w s = true := by
  simp only [checkOne,checkRow,Bool.and_eq_true,decide_eq_true_eq] at left right ⊢
  refine ⟨left.1,left.2.1,?_⟩
  have line (j : Nat) :
      term (shift P (s.rates.map (vertex j (26+2*(j:Int)) w s.base)).sum) s.base +
          value 0 j cap b w s.base =
      term (shift P (s.rates.map (vertex 0 26 w s.base)).sum) s.base + value 0 0 cap b w s.base +
        ((s.rates.map step).sum + s.base.single) * (j:Int) := by
    rw [change_sum,Int.add_mul]
    simp only [term,shift,value,Int.natCast_zero,Int.mul_zero]
    split <;> (try split) <;> omega
  have x := left.2.2
  have y := right.2.2
  rw [line] at x y ⊢
  exact span_le lo hi x y

private theorem center (lo : a ≤ m) (hi : m ≤ c)
    (left : 0 < pos a (26+2*(a:Int)) P k w) (right : 0 < pos c (26+2*(c:Int)) P k w) :
    0 < pos m (26+2*(m:Int)) P k w := by
  have line (j : Nat) : 1 - pos j (26+2*(j:Int)) P k w =
      1 - pos 0 26 P k w + ((P.h+k*w) - P.mx - (P.m:Int)*2) * (j:Int) := by
    simp only [pos,Int.natCast_zero,Int.zero_mul,Int.sub_zero,Int.sub_mul,Int.mul_add,Int.add_mul,
      Int.mul_comm (j:Int) P.mx,Int.mul_comm (j:Int) P.h,Int.mul_comm (j:Int) (k*w),Int.mul_assoc]
    omega
  suffices 1 - pos m (26+2*(m:Int)) P k w ≤ 0 by omega
  rw [line]
  apply span_le lo hi <;> rw [← line] <;> omega

theorem interpolate {cells : List Cell} (lo : a ≤ m) (hi : m ≤ c)
    (left : activeOk 0 a (26+2*(a:Int)) cap b P k l u cells = true)
    (right : activeOk 0 c (26+2*(c:Int)) cap b P k l u cells = true) :
    activeOk 0 m (26+2*(m:Int)) cap b P k l u cells = true := by
  simp only [activeOk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at left right ⊢
  obtain ⟨⟨⟨⟨ll,lu⟩,dom⟩,lls⟩,lus⟩ := left
  obtain ⟨⟨⟨⟨rl,ru⟩,_⟩,rls⟩,rus⟩ := right
  exact ⟨⟨⟨⟨center lo hi ll rl,center lo hi lu ru⟩,dom⟩,
    fun s h => between lo hi (lls s h) (rls s h)⟩,
    fun s h => between lo hi (lus s h) (rus s h)⟩

end Erdos151.Order67.Master.Wide39
