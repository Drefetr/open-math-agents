import CompareInfra
import order67_lean.lower33.Lower33

/-! Transport extract from GeneralLocal.lean. -/
namespace Erdos151.GeneralLocal
open Classical Erdos151.GeneralLower Erdos151.GeneralContactEstimates
open scoped BigOperators

/-- Predicate cardinality agrees between the general layer and the order-67
reduction counting interface. -/
lemma gcount_eq_reduction_count_67 {n : ℕ} (A : Fin n → Prop) :
    gcount A = Erdos151.Order67.Reduction.count A := by
  exact (orderCount_eq_gcount A).symm

lemma exterior_total_eq_finset_67 (f : Fin 67 → ℤ) :
    Erdos151.Order67.Exterior41.total f = ∑ v : Fin 67, f v := by
  have h := List.sum_toFinset f (l := List.finRange 67)
    (List.nodup_finRange 67)
  have hto : (List.finRange 67).toFinset = Finset.univ := by
    ext x; simp
  calc
    Erdos151.Order67.Exterior41.total f = ((List.finRange 67).map f).sum := rfl
    _ = (List.finRange 67).toFinset.sum f := h
    _ = Finset.univ.sum f := by rw [hto]

/-- The witness order transports to the order-67 `Exterior41.order`. -/
lemma order_eq_exterior_order_67 (Q : SimpleGraph (Fin 67)) :
    order Q = Erdos151.Order67.Exterior41.order (toOrderGraph Q) := by
  unfold order Erdos151.Order67.Exterior41.order
  exact gcount_eq_reduction_count_67
    (fun v : Fin 67 => ∃ y : Fin 67, Q.Adj v y)

/-- Ambient graph degree agrees with the order-67 `Reduction.degree`. -/
lemma graphDegree_eq_reduction_degree_67 (Q : SimpleGraph (Fin 67))
    (v : Fin 67) :
    graphDegree Q v =
      Erdos151.Order67.Reduction.degree (toOrderGraph Q) v := by
  unfold graphDegree Erdos151.Order67.Reduction.degree
  exact (gcount_eq_reduction_count_67
    (fun u : Fin 67 => Q.Adj v u)).symm

/-- Twice the edge count agrees with the order-67 `Exterior41.twice`. -/
lemma twice_eq_exterior_twice_67 (Q : SimpleGraph (Fin 67)) :
    twice Q = Erdos151.Order67.Exterior41.twice (toOrderGraph Q) := by
  rw [← Erdos151.Order67.Exterior41.sum_degree (toOrderGraph Q)]
  unfold twice
  rw [exterior_total_eq_finset_67]
  apply Finset.sum_congr rfl
  intro v _
  rw [graphDegree_eq_reduction_degree_67 Q v]

/-- Excess transports to the order-67 `Lower33.exc`. -/
lemma exc_eq_lower33_exc_67 (Q : SimpleGraph (Fin 67)) :
    exc Q = Erdos151.Order67.Lower33.exc (toOrderGraph Q) := by
  unfold exc Erdos151.Order67.Lower33.exc
  rw [twice_eq_exterior_twice_67, order_eq_exterior_order_67]

end Erdos151.GeneralLocal
