import Order67ThirteenHighTenGrade23Scalar

/-! Two score sums pin down all eight degrees and all eight grades. -/
namespace Erdos151.Order67.EightExterior
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
variable {V : Type*} {P : Finset V} {d g l : V → Nat}

theorem grade23_shape (size : P.card=8) (hD : (∑ y∈P,d y)≤18)
    (hB : 23=∑ y∈P,(g y-5)) (hL : 60≤∑ y∈P,l y)
    (row : ∀ y∈P,rowOK (d y) (g y) (l y) false false=true)
    (thin : ∀ y∈P,d y≤3) :
    (∀ y∈P, (d y=1 ∧ g y=8) ∨ (d y=2 ∧ g y=7 ∧ 9≤l y) ∨ (d y=3 ∧ g y=9)) ∧
    (P.filter fun y => d y=1).card=1 ∧ (P.filter fun y => d y=2).card=4 ∧
    (P.filter fun y => d y=3).card=3 := by
  let h := histogram P d
  have hd (y) (hy : y∈P) : 1≤d y ∧ d y≤5 := by
    have r := row y hy
    simp only [rowOK,decide_eq_true_eq] at r
    exact ⟨r.1,r.2.1⟩
  have sz := histogram_dot P d (fun _ => 1) (fun _ => 1) hd (fun _ _ => rfl)
  change h.one*1+h.two*1+h.three*1+h.four*1+h.five*1 = _ at sz
  simp only [mul_one,sum_const,smul_eq_mul,size] at sz
  have tot := histogram_dot P d d id hd (fun _ _ => rfl)
  change h.one*1+h.two*2+h.three*3+h.four*4+h.five*5 = _ at tot
  let f (i : Nat) := if i=1 then 12 else if i=2 then 14 else 13
  let b (i : Nat) := if i=3 then 21 else 18
  have a2 (y) (hy : y∈P) : 2*(g y-5)+l y≤f (d y) := by
    exact ((point_ok (row y hy)).2 (thin y hy)).1
  have a4 (y) (hy : y∈P) : 4*(g y-5)+l y≤b (d y) := by
    exact ((point_ok (row y hy)).2 (thin y hy)).2.1
  have f2 := histogram_dot P d (fun y => f (d y)) f hd (fun _ _ => rfl)
  have f4 := histogram_dot P d (fun y => b (d y)) b hd (fun _ _ => rfl)
  change h.one*12+h.two*14+h.three*13+h.four*13+h.five*13 = _ at f2
  change h.one*18+h.two*18+h.three*21+h.four*18+h.five*18 = _ at f4
  have s2 := sum_le_sum a2
  have s4 := sum_le_sum a4
  rw [sum_add_distrib,←mul_sum] at s2 s4
  have counts : h.one=1 ∧ h.two=4 ∧ h.three=3 ∧ h.four=0 ∧ h.five=0 := by omega
  have pay := score_at_member P _ _ 1 a4 (by rw [sum_add_distrib,←mul_sum]; omega)
  have spec (y) (hy : y∈P) :
      (d y=1 ∧ g y=8) ∨ (d y=2 ∧ 7≤g y ∧ (g y=7 → 9≤l y)) ∨ (d y=3 ∧ g y=9) := by
    exact ((point_ok (row y hy)).2 (thin y hy)).2.2 (pay y hy)
  let m (i : Nat) := if i=1 then 3 else if i=2 then 2 else 4
  have msum := histogram_dot P d (fun y => m (d y)) m hd (fun _ _ => rfl)
  change h.one*3+h.two*2+h.three*4+h.four*4+h.five*4 = _ at msum
  have lo (y) (hy : y∈P) : m (d y)≤g y-5 := by
    rcases spec y hy with h|h|h <;> unfold m <;> split_ifs <;> omega
  have hi := score_at_member P _ _ 0 lo (by omega)
  refine ⟨?_,counts.1,counts.2.1,counts.2.2.1⟩
  intro y hy
  have t := hi y hy
  rcases spec y hy with a|a|a
  · exact Or.inl a
  · rw [a.1] at t
    change g y-5≤2+0 at t
    have eq : g y=7 := by omega
    exact Or.inr (Or.inl ⟨a.1,eq,a.2.2 eq⟩)
  · exact Or.inr (Or.inr a)

#print axioms grade23_shape
end Erdos151.Order67.EightExterior
