import Order67ThirteenHighTenGrade23Shape

/-! A thin exterior row at bonus 22 requires an exchange and at least two degree-three neighbours. -/
namespace Erdos151.Order67.EightExterior
open Finset
open scoped Classical
variable {V : Type*} {P : Finset V} {d g l : V → Nat}

theorem grade22_thin_data (size : P.card=8) (hD : (∑ y∈P,d y)≤17)
    (hB : 22≤∑ y∈P,(g y-5)) (hL : 60≤∑ y∈P,l y)
    (row : ∀ y∈P,rowOK (d y) (g y) (l y) false false=true)
    (thin : ∀ y∈P,d y≤3) :
    2≤(P.filter fun y => d y=3).card ∧
    (P.filter fun y => d y=2 ∧ 8≤g y).card≤3 ∧
    ∃ y∈P, d y=2 ∧ g y=7 ∧ 8≤l y := by
  have hi (y) (hy : y∈P) :
      4*(g y-5)+l y≤18+(if d y=3 then 3 else 0) := by
    have h := ((point_ok (row y hy)).2 (thin y hy)).2.1
    unfold highScore at h
    split_ifs at * <;> omega
  have t := sum_le_sum hi
  rw [sum_add_distrib,←mul_sum,sum_add_distrib,←sum_filter,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,size] at t
  have many : 2≤(P.filter fun y => d y=3).card := by omega
  refine ⟨many,?_,?_⟩
  · have lo (y) (hy : y∈P) :
        2*(g y-5)+l y+(if d y=3 then 1 else 0)+(if d y=2 ∧ 8≤g y then 2 else 0)≤14 := by
      have h := ((point_ok (row y hy)).2 (thin y hy)).1
      by_cases b : d y=2 ∧ 8≤g y
      · obtain ⟨r,e⟩ := (point_ok (row y hy)).1 (by omega)
        by_cases q : 11+d y≤2*(g y-5)+l y
        · have := e q
          omega
        split_ifs <;> omega
      unfold lowScore at h
      split_ifs at * <;> omega
    have a := sum_le_sum lo
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,←sum_filter,
      sum_const,sum_const,sum_const,smul_eq_mul,smul_eq_mul,smul_eq_mul,size] at a
    omega
  · by_contra no
    have lo (y) (hy : y∈P) :
        2*(g y-5)+l y+(if d y=3 then 1 else 0)≤11+d y := by
      obtain ⟨r,e⟩ := (point_ok (row y hy)).1 (fun h => no ⟨y,hy,h⟩)
      split
      · by_cases q : 11+d y≤2*(g y-5)+l y
        · have := e q
          omega
        omega
      omega
    have a := sum_le_sum lo
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←sum_filter,
      sum_const,sum_const,smul_eq_mul,smul_eq_mul,size] at a
    omega

#print axioms grade22_thin_data
end Erdos151.Order67.EightExterior
