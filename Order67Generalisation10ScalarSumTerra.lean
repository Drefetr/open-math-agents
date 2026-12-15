import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-! Generic finite summation for Generalisation 10's scalar row. -/
namespace Erdos151.Order67.Generalisation10

open Finset

/-- On a finite symmetric incidence relation, the total neighbour-degree
sum equals the sum of squared degrees. -/
theorem symmetric_neighbor_degree_sum {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (d : V → ℕ)
    (hsym : ∀ x y, adj x y ↔ adj y x)
    (hdegree : ∀ x, (∑ y, if adj x y then 1 else 0) = d x) :
    (∑ x, ∑ y, if adj x y then d y else 0) = ∑ x, d x * d x := by
  classical
  calc
    (∑ x, ∑ y, if adj x y then d y else 0) =
        ∑ y, ∑ x, if adj x y then d y else 0 := Finset.sum_comm
    _ = ∑ y, d y * (∑ x, if adj y x then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro y hy
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h : adj y x
      · have h' : adj x y := (hsym y x).mp h
        simp [h, h']
      · have h' : ¬ adj x y := fun hxy => h ((hsym x y).mp hxy)
        simp [h, h']
    _ = ∑ y, d y * d y := by simp only [hdegree]

/-- Summing the pointwise row inequalities cancels the degree-square terms.
The resulting additive form is equivalent to `(n - 2*p)*E ≥ n*c`
when `2*p ≤ n`. -/
theorem scalar_row_sum {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (d : V → ℕ)
    (E p c : ℕ)
    (hsym : ∀ x y, adj x y ↔ adj y x)
    (hdegree : ∀ x, (∑ y, if adj x y then 1 else 0) = d x)
    (hhandshake : (∑ x, d x) = 2 * E)
    (hrow : ∀ x, (∑ y, if adj x y then d y else 0) + c + p * d x ≤ E + d x * d x) :
    Fintype.card V * c + 2 * p * E ≤ Fintype.card V * E := by
  classical
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ => hrow x)
  simp only [Finset.sum_add_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ, ← Finset.mul_sum] at hs
  rw [symmetric_neighbor_degree_sum adj d hsym hdegree, hhandshake] at hs
  nlinarith

#print axioms symmetric_neighbor_degree_sum
#print axioms scalar_row_sum
end Erdos151.Order67.Generalisation10

namespace Erdos151.Order67.Generalisation10

open Finset SimpleGraph

/-- Graph form of scalar-row summation: all graph counting identities are
proved here, so the only nontrivial premise is the pointwise row bound. -/
theorem simple_graph_scalar_sum {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (p c : ℕ)
    (hrow : ∀ x, (∑ y ∈ G.neighborFinset x, G.degree y) + c + p * G.degree x ≤
      G.edgeFinset.card + G.degree x * G.degree x) :
    n * c + 2 * p * G.edgeFinset.card ≤ n * G.edgeFinset.card := by
  classical
  have hsets (x : Fin n) : univ.filter (G.Adj x) = G.neighborFinset x := by
    ext y
    simp
  have hd (x : Fin n) : (∑ y, if G.Adj x y then (1 : ℕ) else 0) = G.degree x := by
    rw [← sum_filter, hsets, sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
    simp
  have hr (x : Fin n) :
      (∑ y, if G.Adj x y then G.degree y else 0) + c + p * G.degree x ≤
        G.edgeFinset.card + G.degree x * G.degree x := by
    simpa only [← sum_filter, hsets] using hrow x
  have hs := scalar_row_sum G.Adj (fun y => G.degree y) G.edgeFinset.card p c
    (fun _ _ => ⟨fun h => h.symm, fun h => h.symm⟩) hd G.sum_degrees_eq_twice_card_edges hr
  simpa only [Fintype.card_fin] using hs

#print axioms simple_graph_scalar_sum
end Erdos151.Order67.Generalisation10
