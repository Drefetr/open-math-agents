import order67_lean.master.ConflictPoint37

/-! A small list of extremal incidence triples suffices for every
nonnegative price vector. The packed indices only supply witnesses.
Their coverage and the direction of all three inequalities are checked. -/
namespace Erdos151.Order67.Master.Conflict37.Hull
open Conflict37

def Row (n b t z i j : Nat) : Prop :=
  z ≤ (if b = 11 then 8 else 3) ∧
  i ≤ (14-b)*t ∧ j ≤ (14-b)*(b-t) ∧
  z+i+j ≤ n-(b-t) ∧
  2*(z+j) ≤ (b-t)*(27-2*b+(b-t)) ∧
  (b = 12 → z = 3 → 3 ≤ b-t)

instance (n b t z i j : Nat) : Decidable (Row n b t z i j) := by unfold Row; infer_instance

structure Table where
  len : Nat
  sum : Nat
  port : Nat
  cost : Nat
  pick : Nat

def atByte (code i : Nat) : Nat := (code >>> (8*i)) % 256

def valid (s : Table) (n b t : Nat) : Bool :=
  (List.range (if b = 11 then 9 else 4)).all fun z =>
    (List.range ((14-b)*t+1)).all fun i =>
      (List.range ((14-b)*(b-t)+1)).all fun j =>
        let a := 2*z+i+j
        let k := atByte s.pick (13*a+j)
        decide (Row n b t z i j → k < s.len ∧ a ≤ atByte s.sum k ∧ atByte s.port k ≤ j ∧
          atByte s.cost k ≤ demand b t z i j)

def test (s : Table) (x y c : Nat) (f lim : Int) : Bool :=
  (List.range s.len).all fun k =>
    decide ((x:Int)*atByte s.sum k - (y:Int)*atByte s.port k +
      (c:Int)*(lim - (atByte s.cost k:Int)) ≤ f)

theorem bound {s : Table} {n n' b t z i j : Nat} {x y c : Nat} {f lim : Int}
    (ok : valid s n' b t = true) (fit : test s x y c f lim = true) (sub : n ≤ n')
    (row : Row n b t z i j) :
    (x:Int)*(2*(z:Int)+i+j) - (y:Int)*j + (c:Int)*(lim - (demand b t z i j:Int)) ≤ f := by
  have big : Row n' b t z i j :=
    ⟨row.1,row.2.1,row.2.2.1,Nat.le_trans row.2.2.2.1 (Nat.sub_le_sub_right sub _),row.2.2.2.2⟩
  have := row.1
  have := row.2.1
  have := row.2.2.1
  unfold valid at ok
  have w := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok z
    (List.mem_range.mpr (by split_ifs at * <;> omega))) i (List.mem_range.mpr (by omega))) j
      (List.mem_range.mpr (by omega))) big
  let k := atByte s.pick (13*(2*z+i+j)+j)
  have a : 2*z+i+j ≤ atByte s.sum k := w.2.1
  have r : atByte s.port k ≤ j := w.2.2.1
  have d : atByte s.cost k ≤ demand b t z i j := w.2.2.2
  unfold test at fit
  have paid := of_decide_eq_true (List.all_eq_true.mp fit k (List.mem_range.mpr w.1))
  have m := Int.mul_le_mul_of_nonneg_left
    (show 2*(z:Int)+i+j ≤ (atByte s.sum k:Int) by omega) (Int.natCast_nonneg x)
  have u := Int.mul_le_mul_of_nonneg_left
    (show (atByte s.port k:Int) ≤ j by omega) (Int.natCast_nonneg y)
  have l := Int.mul_le_mul_of_nonneg_left
    (show lim - (demand b t z i j:Int) ≤ lim - (atByte s.cost k:Int) by omega) (Int.natCast_nonneg c)
  omega

end Erdos151.Order67.Master.Conflict37.Hull
