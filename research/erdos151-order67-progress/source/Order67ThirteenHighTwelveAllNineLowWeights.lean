import Order67ThirteenHighTwelveAllNineLowUnion

/-!
Second weights. These avoid the high-graph classification. A finite set U
may contain unused lows. Each element l has a total incidence d l. The
two families of rows together use at most d l of those incidences.
-/
namespace Erdos151.Order67.LowUnion
open Finset

theorem priced_point {a t d : ℕ} (hm : a + t ≤ d) (hd : d ≤ 5) :
    24*a + 14*t + 6*d ≤ 30 + 15*(a*(d-1)) + 5*(t*(d-1)) := by
  interval_cases d <;> norm_num at * <;> omega

theorem priced_rows {V W : Type*} [DecidableEq W]
    {A T : Finset V} {U : Finset W} {R Q : V → Finset W} {d : W → ℕ}
    (hR : ∀ v ∈ A, R v ⊆ U) (hQ : ∀ v ∈ T, Q v ⊆ U)
    (hm : ∀ l ∈ U, (A.filter fun v => l ∈ R v).card +
      (T.filter fun v => l ∈ Q v).card ≤ d l)
    (hd : ∀ l ∈ U, d l ≤ 5) :
    24*(∑ v ∈ A, (R v).card) + 14*(∑ v ∈ T, (Q v).card) + 6*(∑ l ∈ U, d l) ≤
      30*U.card + 15*(∑ v ∈ A, ∑ l ∈ R v, (d l - 1)) +
      5*(∑ v ∈ T, ∑ l ∈ Q v, (d l - 1)) := by
  have h := sum_le_sum (s := U) (fun l hl => priced_point (hm l hl) (hd l hl))
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_const, smul_eq_mul, Nat.mul_comm U.card 30] at h
  simp only [← mul_sum] at h
  have ha := retained_sum hR (fun _ => 1)
  have ht := retained_sum hQ (fun _ => 1)
  simp only [sum_const, smul_eq_mul, mul_one] at ha ht
  rw [ha, ht, retained_sum hR (fun l => d l - 1), retained_sum hQ (fun l => d l - 1)]
  exact h

/-- Numerical interface. The two bounds with a factor of four follow
by counting the edges from an independent subset of the A vertices. -/
theorem priced_contradiction {a t p u D M N E F cA cT : ℕ}
    (hSize : a+t=13) (hA : 7≤a) (hU : u≤44+p)
    (hCp : 4*p≤2*a+D) (hC6 : D<a → 24≤2*a+D)
    (hC : cA+cT=3*t)
    (hLeft : 90*a+5*cA+10*D+15*E≤24*M)
    (hRight : 30*t+5*cT+5*F≤14*N)
    (hPool : 24*M+14*N+6*(7*a+6*t)≤30*u+15*E+5*F) : False := by
  have hMain : 51*a+10*D≤267+30*p := by omega
  have hSmall : 72*a+5*D≤534 := by omega
  have hSix := hC6 (by omega)
  omega

#print axioms priced_point
#print axioms priced_rows
#print axioms priced_contradiction

end Erdos151.Order67.LowUnion
