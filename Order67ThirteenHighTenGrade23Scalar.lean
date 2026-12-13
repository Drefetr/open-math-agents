import Order67ThirteenHighTenGrade23Point
import Order67ThirteenHighTenGrade24RowsArithmeticTerra

/-! The grade-23 boundary has only one possible degree and grade profile. -/
namespace Erdos151.Order67.EightExterior
open Finset
open scoped Classical
set_option maxHeartbeats 1800000
variable {V : Type*} {P : Finset V} {d g l : V → Nat}

theorem score_at_member (P : Finset V) (f b : V → Nat) (k : Nat)
    (pt : ∀ y∈P, f y≤b y) (total : (∑ y∈P,b y)≤(∑ y∈P,f y)+k) :
    ∀ y∈P, b y≤f y+k := by
  intro y hy
  have small := sum_le_sum (s:=P.erase y) (fun v hv => pt v (mem_erase.mp hv).2)
  have := sum_erase_add P f hy
  have := sum_erase_add P b hy
  omega

theorem grade23_thin (size : P.card=8) (hD : (∑ y∈P,d y)≤18)
    (hB : 23=∑ y∈P,(g y-5)) (hL : 60≤∑ y∈P,l y)
    (row : ∀ y∈P,rowOK (d y) (g y) (l y) false false=true)
    (six : ∀ u∈P, d u=2 → g u=6 → 10≤l u → (∑ v∈P,(d v-3))≤2)
    (seven : ∀ u∈P, d u=2 → g u=7 → 8≤l u → (∑ v∈P,(d v-3))≤0) :
    ∀ y∈P, d y≤3 := by
  by_contra! large
  obtain ⟨w,hw,dw⟩ := large
  have cost := single_le_sum (s:=P) (f:=fun v => d v-3) (fun _ _ => Nat.zero_le _) hw
  have pt (y) (hy : y∈P) : 2*(g y-5)+l y≤11+d y := by
    have r := row y hy
    have no : ¬(d y=2 ∧ g y=7 ∧ 8≤l y) := by
      rintro ⟨a,b,c⟩
      have := seven y hy a b c
      omega
    exact ((point_ok r).1 no).1
  have total := sum_le_sum pt
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,size,←mul_sum] at total
  have D : (∑ y∈P,d y)=18 := by omega
  have eq := score_at_member P _ _ 0 pt (by
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,size,←mul_sum]
    omega)
  have spec (y) (hy : y∈P) :
      (d y=1 ∧ g y≤8) ∨ (d y=2 ∧ g y=6 ∧ 10≤l y) ∨ (d y=4 ∧ g y≤9) := by
    have r := row y hy
    have t := eq y hy
    have no : ¬(d y=2 ∧ g y=7 ∧ 8≤l y) := by
      rintro ⟨a,b,c⟩
      have := seven y hy a b c
      omega
    exact ((point_ok r).1 no).2 (by omega)
  have bounds (y) (hy : y∈P) : 2*(g y-5)+4*d y≤10+14*(d y-3) := by
    rcases spec y hy with h|h|h <;> omega
  have s := sum_le_sum bounds
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,size,←mul_sum,←mul_sum,←mul_sum] at s
  have onefour (y) (hy : y∈P) : d y=1+3*(d y-3) := by
    rcases spec y hy with h|h|h
    · omega
    · have := six y hy h.1 h.2.1 h.2.2
      omega
    · omega
  have last := sum_congr rfl onefour
  rw [sum_add_distrib,sum_const,smul_eq_mul,size,←mul_sum] at last
  rw [D] at last
  omega

#print axioms grade23_thin
end Erdos151.Order67.EightExterior
