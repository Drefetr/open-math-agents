import Order67G11BandPoint

/-! Sum the vertex bounds using the original high and heavy counts.
The empty set gives the coloured case. The live set uses the lower
bound on the number of active vertices and a nonnegative price. -/
namespace Erdos151.Order67.G11.TwentyFive
open Finset SimpleGraph G12
open scoped Classical

variable (G : SimpleGraph (Fin 67))

private theorem rewrite_local (C : Band.Certificate) (A : Finset (Fin 67)) (v : Fin 67) :
    Band.localBound C (flag A v) (bareDegree G v) ≤
      C.low + (if 6 ≤ bareDegree G v then C.high-C.low else 0) -
      (if v ∈ Band.heavySet G then C.theta else 0) - (if v ∈ A then C.core else 0) := by
  simp only [Band.localBound,flag,decide_eq_true_eq,Band.heavySet,mem_filter,mem_univ,true_and]
  split <;> omega

theorem sum_local {k : Nat} (C : Band.Certificate) (A : Finset (Fin 67))
    (r : Nat) (g : Fin 67 → Int)
    (hc : Erdos151.Order67.highCount G = k) (nu : C.L.nu = 0)
    (core : (r : Int)*C.core ≤ (A.card : Int)*C.core)
    (bound : ∀ v, g v ≤ Band.localBound C (flag A v) (bareDegree G v)) :
    Band.globalCost C.L (Band.heavySet G).card A.card + (∑ v, g v) ≤
      Band.population C k (Band.heavySet G).card r := by
  have sum := sum_le_sum (s := univ) fun v _ => (bound v).trans (rewrite_local G C A v)
  rw [sum_sub_distrib,sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    filter_mem_eq_inter,univ_inter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,sum_const,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at sum
  have count : (univ.filter fun v => 6 ≤ bareDegree G v).card = k := hc
  rw [count] at sum
  unfold Band.population Band.globalCost
  rw [nu]
  omega

#print axioms sum_local
end Erdos151.Order67.G11.TwentyFive
