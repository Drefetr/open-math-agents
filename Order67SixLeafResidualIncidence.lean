import Order67SixLeafAllTIncidence
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Lean.Elab.Tactic.Omega

/-! General incidence equation with six degree-one leaves. -/

namespace Erdos151.Order67
open Finset SimpleGraph Classical

/-- Six leaf incidences and degree-three marked highs give the general
residual incidence equation for the bare graph induced on W. -/
theorem six_leaf_residual_edge_equation {n : Nat} {G : SimpleGraph (Fin n)}
    (V W T U : Finset (Fin n))
    (hVW : Disjoint V W) (hTU : Disjoint T U) (hW : W = T ∪ U)
    (hV : V.card = 6)
    (hLeaf : ∀ v ∈ V, bareContacts G W v = 1)
    (hTdegree : ∀ t ∈ T, bareContacts G (V ∪ W) t = 3) :
    2 * (sixLeafAllTBareGraph G W).edgeFinset.card + 6 =
      3 * T.card + ∑ u ∈ U, bareContacts G (V ∪ W) u := by
  let H := V ∪ W
  let f : Fin n → Nat := fun x => bareContacts G H x
  have hTsum : (∑ t ∈ T, f t) = 3 * T.card := by
    calc
      _ = ∑ _t ∈ T, (3 : Nat) := sum_congr rfl (fun t ht => hTdegree t ht)
      _ = 3 * T.card := by simp [mul_comm]
  have hAmbient : (∑ w ∈ W, f w) =
      3 * T.card + ∑ u ∈ U, bareContacts G H u := by
    have hExpand : (∑ w ∈ W, f w) = (∑ t ∈ T, f t) + ∑ u ∈ U, f u := by
      rw [hW, sum_union hTU]
    rw [hExpand, hTsum]
  have hCross : (∑ w ∈ W, bareContacts G V w) = 6 := by
    rw [sum_bareContacts_comm]
    calc
      (∑ v ∈ V, bareContacts G W v) = ∑ _v ∈ V, (1 : Nat) :=
        sum_congr rfl hLeaf
      _ = 6 := by simp [hV]
  have hSplit (w : Fin n) :
      bareContacts G H w = bareContacts G V w + bareContacts G W w := by
    unfold bareContacts H
    rw [filter_union, card_union_of_disjoint
      (hVW.mono (filter_subset _ _) (filter_subset _ _))]
  have hBareSum : (∑ w ∈ W, bareContacts G W w) + 6 =
      3 * T.card + ∑ u ∈ U, bareContacts G H u := by
    have hSumSplit : (∑ w ∈ W, bareContacts G H w) =
        (∑ w ∈ W, bareContacts G V w) + (∑ w ∈ W, bareContacts G W w) := by
      calc
        _ = ∑ w ∈ W, (bareContacts G V w + bareContacts G W w) :=
          sum_congr rfl (fun w _ => hSplit w)
        _ = _ := sum_add_distrib
    rw [hSumSplit, hCross] at hAmbient
    omega
  let F := sixLeafAllTBareGraph G W
  have hGraphSum : (∑ x : W, F.degree x) = 2 * F.edgeFinset.card :=
    F.sum_degrees_eq_twice_card_edges
  simp_rw [show ∀ x : W, F.degree x = bareContacts G W x.val from
    fun x => six_leaf_all_t_graph_degree G W x] at hGraphSum
  rw [← Finset.sum_subtype W (fun _ => Iff.rfl) (bareContacts G W)] at hGraphSum
  have hBareSum' := hBareSum
  simp only [H] at hBareSum'
  change 2 * F.edgeFinset.card + 6 =
    3 * T.card + ∑ u ∈ U, bareContacts G (V ∪ W) u
  omega

/-- With three degree-three marked highs, the residual degree sum is odd. -/
theorem six_leaf_three_t_residual_sum_odd {n : Nat} {G : SimpleGraph (Fin n)}
    (V W T U : Finset (Fin n))
    (hVW : Disjoint V W) (hTU : Disjoint T U) (hW : W = T ∪ U)
    (hV : V.card = 6) (hT : T.card = 3)
    (hLeaf : ∀ v ∈ V, bareContacts G W v = 1)
    (hTdegree : ∀ t ∈ T, bareContacts G (V ∪ W) t = 3) :
    Odd (∑ u ∈ U, bareContacts G (V ∪ W) u) := by
  have hEq := six_leaf_residual_edge_equation V W T U hVW hTU hW hV hLeaf hTdegree
  refine ⟨(sixLeafAllTBareGraph G W).edgeFinset.card - 2, ?_⟩
  simp [hT] at hEq
  omega

/-- With four degree-three marked highs, the residual degree sum is even. -/
theorem six_leaf_four_t_residual_sum_even {n : Nat} {G : SimpleGraph (Fin n)}
    (V W T U : Finset (Fin n))
    (hVW : Disjoint V W) (hTU : Disjoint T U) (hW : W = T ∪ U)
    (hV : V.card = 6) (hT : T.card = 4)
    (hLeaf : ∀ v ∈ V, bareContacts G W v = 1)
    (hTdegree : ∀ t ∈ T, bareContacts G (V ∪ W) t = 3) :
    Even (∑ u ∈ U, bareContacts G (V ∪ W) u) := by
  have hEq := six_leaf_residual_edge_equation V W T U hVW hTU hW hV hLeaf hTdegree
  refine ⟨(sixLeafAllTBareGraph G W).edgeFinset.card - 3, ?_⟩
  simp [hT] at hEq
  omega

end Erdos151.Order67
