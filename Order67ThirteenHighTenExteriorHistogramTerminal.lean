import Order67ThirteenHighTenExteriorHistogramSum

/-! Both charges use the same omitted vertex and same selected four highs. -/
namespace Erdos151.Order67.EightExterior
open Finset
open scoped Classical

theorem has_terminal_of_physical_ledger {V : Type*} [DecidableEq V] (P : Finset V) (d : V → Nat) {y : V}
    (hy : y∈P) (small : d y≤2) (size : P.card=8) (hd : ∀ z∈P, 1≤d z ∧ d z≤5)
    {g c t m j : Nat} (hc : c≤8) (ht : t≤3) (mj : m+j≤3)
    (first : c+4*m+j≤(∑ z∈P,d z)-8)
    (second : 5*m+2*j+c≤(∑ z∈P,d z)-8+t)
    (strong : 20+g+(∑ z∈P.erase y,(d z-2-(if d z+t≤5 then 1 else 0)))≤24+2*m+j)
    (other : 20+g+((∑ z∈P.erase y,(d z-2))-c)≤24+2*m+j) :
    hasTerminal (histogram P d) g=true := by
  classical
  apply has_terminal_of_witness (c:=c) (t:=t) (m:=m) (j:=j) hc ht (by omega) (by omega)
  have n := sum_le_sum (s:=P) (f:=fun _ => 1) (g:=d) (fun z hz => (hd z hz).1)
  simp only [sum_const,smul_eq_mul,mul_one,size] at n
  have full := histogram_dot P d d id hd (fun _ _ => rfl)
  have hi := histogram_dot P d (fun z => d z-2-(if d z+t≤5 then 1 else 0))
    (fun i => i-2-(if i+t≤5 then 1 else 0)) hd (fun _ _ => rfl)
  have lo := histogram_dot P d (fun z => d z-2) (fun i => i-2) hd (fun _ _ => rfl)
  have cz : d y-2=0 := Nat.sub_eq_zero_of_le small
  rw [←sum_erase_add _ _ hy,cz,Nat.zero_sub,Nat.add_zero] at hi
  rw [←sum_erase_add _ _ hy,cz,Nat.add_zero] at lo
  simp only [terminalAt,decide_eq_true_eq,Histogram.total,full,strongCharge,hi,lo]
  refine ⟨mj,by omega,by omega,?_⟩
  omega

#print axioms has_terminal_of_physical_ledger
end Erdos151.Order67.EightExterior