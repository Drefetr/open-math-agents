import Order67G11FuelCount

namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v : V} {p : V → V} {X : Finset V} {ends : V → Finset V}
    {i j k x y z : V}
local notation "S" => G.neighborFinset v

theorem impossible_small (h : Assignment G v p X ends) (low : bareDegree G v ≤ 5)
    (few : Repair.excess G v ≤ 2) : False := by
  let W := row G v p X ends
  let L := loss G v p X
  have count : (∑ i ∈ S, if (W i).marked then 0 else 5) ≤ 25 := by
    have mk : (S).filter (fun i => ¬ (W i).marked = true) = univ.filter (Bare G v) := by
      ext i
      simp only [W,row,mem_filter,decide_eq_true_eq,mem_neighborFinset,not_not,
        mem_univ,true_and]
      exact and_iff_right_of_imp (fun b => b.1)
    rw [sum_ite,mk,sum_const_zero,zero_add,sum_const,smul_eq_mul]
    unfold bareDegree at low
    omega
  have eq (i : V) (hi : i ∈ S) : (W i).b + L i = bareDegree G i := by
    have := h.bare_sum hi
    change bareDegree G i - loss G v p X i + loss G v p X i = _
    omega
  have charge : 186 + 2*Repair.excess G v ≤ ∑ i ∈ S, Fuel.aa (W i) (L i) := by
    refine h.total.trans (sum_le_sum fun i hi => ?_)
    unfold Fuel.aa
    rw [eq i hi]
    by_cases b : Bare G v i <;> simp [W,row,b]
  have quote := sum_le_sum (s:=S) fun i hi =>
    Fuel.scalar (W i) (L i) (h.row_valid hi)
      (by
        intro m
        rw [eq i hi]
        have nx : ¬ Bare G v i := by simpa [W,row] using m
        have as : i ∈ markedNbrs G v := mem_filter.mpr
          ⟨mem_univ _,(G.mem_neighborFinset _ _).mp hi,nx⟩
        rw [add_comm]
        exact (h.bound i as).1)
      (by
        rw [eq i hi]
        have := Generalisation12.Luna.original_partition G i
        have := h.hd i
        omega)
  have upper := h.both_charges
  have lost := h.losses
  have pairs := h.sum_pairs
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,h.cardS] at quote upper
  unfold W L at quote charge
  unfold W at count
  omega

#print axioms impossible_small
end Erdos151.Order67.G11.PrivatePath
