import Order67SixLeafAllTIncidence
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Parity bridge for six degree-three highs and two remaining highs. -/

namespace Erdos151.Order67
open Finset SimpleGraph Classical

/-- When `W = T ∪ {u,v}`, the ambient high-incidence sum over W is the
degree-three contribution of T plus the two residual high degrees. -/
theorem six_t_ambient_degree_sum {n : Nat} {G : SimpleGraph (Fin n)}
    (V W T : Finset (Fin n)) (u v : Fin n)
    (hT : T.card = 6)
    (hW : W = T ∪ {u, v}) (huT : u ∉ T) (hvT : v ∉ T) (huv : u ≠ v)
    (hDegree : ∀ t ∈ T, bareContacts G (V ∪ W) t = 3) :
    (∑ w ∈ W, bareContacts G (V ∪ W) w) =
      18 + bareContacts G (V ∪ W) u + bareContacts G (V ∪ W) v := by
  let f : Fin n → Nat := fun x => bareContacts G (V ∪ W) x
  have hTsum : (∑ t ∈ T, f t) = 18 := by
    calc
      _ = ∑ _t ∈ T, (3 : Nat) := sum_congr rfl (fun t ht => hDegree t ht)
      _ = 18 := by simp [hT]
  have hDisj : Disjoint T ({u, v} : Finset (Fin n)) := by
    apply Finset.disjoint_left.mpr
    intro z hzT hzPair
    simp only [mem_insert, mem_singleton] at hzPair
    rcases hzPair with rfl | rfl
    · exact huT hzT
    · exact hvT hzT
  have hExpand : (∑ w ∈ W, f w) = (∑ t ∈ T, f t) + f u + f v := by
    rw [hW, sum_union hDisj]
    simp [f, huv] <;> omega
  rw [hExpand, hTsum]

/-- Six leaves each attach once into W. After removing those six incidences,
the bare graph induced on W has degree sum `12 + h(u) + h(v)`, where the two
residual degrees count contacts into all of `V ∪ W`. -/
theorem six_t_residual_high_degree_edge_equation {n : Nat} {G : SimpleGraph (Fin n)}
    (V W T : Finset (Fin n)) (u v : Fin n)
    (hVW : Disjoint V W) (hV : V.card = 6) (hT : T.card = 6)
    (hW : W = T ∪ {u, v}) (huT : u ∉ T) (hvT : v ∉ T) (huv : u ≠ v)
    (hLeaf : ∀ x ∈ V, bareContacts G W x = 1)
    (hDegree : ∀ t ∈ T, bareContacts G (V ∪ W) t = 3) :
    2 * (sixLeafAllTBareGraph G W).edgeFinset.card =
      12 + bareContacts G (V ∪ W) u + bareContacts G (V ∪ W) v := by
  let H := V ∪ W
  have hAmbient := six_t_ambient_degree_sum V W T u v hT hW huT hvT huv hDegree
  have hCross : (∑ w ∈ W, bareContacts G V w) = 6 := by
    rw [sum_bareContacts_comm]
    calc
      (∑ x ∈ V, bareContacts G W x) = ∑ _x ∈ V, (1 : Nat) :=
        sum_congr rfl hLeaf
      _ = 6 := by simp [hV]
  have hSplit (w : Fin n) :
      bareContacts G (V ∪ W) w = bareContacts G V w + bareContacts G W w := by
    unfold bareContacts
    rw [filter_union, card_union_of_disjoint
      (hVW.mono (filter_subset _ _) (filter_subset _ _))]
  have hBareSum : (∑ w ∈ W, bareContacts G W w) =
      12 + bareContacts G (V ∪ W) u + bareContacts G (V ∪ W) v := by
    have hSumSplit : (∑ w ∈ W, bareContacts G (V ∪ W) w) =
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
  rw [hBareSum] at hGraphSum
  simpa [H, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hGraphSum.symm

/-- The edge equation makes the two residual high degrees have equal parity. -/
theorem six_t_residual_high_degrees_even {n : Nat} {G : SimpleGraph (Fin n)}
    (V W T : Finset (Fin n)) (u v : Fin n)
    (hVW : Disjoint V W) (hV : V.card = 6) (hT : T.card = 6)
    (hW : W = T ∪ {u, v}) (huT : u ∉ T) (hvT : v ∉ T) (huv : u ≠ v)
    (hLeaf : ∀ x ∈ V, bareContacts G W x = 1)
    (hDegree : ∀ t ∈ T, bareContacts G (V ∪ W) t = 3) :
    Even (bareContacts G (V ∪ W) u + bareContacts G (V ∪ W) v) := by
  have hEq := six_t_residual_high_degree_edge_equation V W T u v hVW hV hT
    hW huT hvT huv hLeaf hDegree
  refine ⟨(sixLeafAllTBareGraph G W).edgeFinset.card - 6, ?_⟩
  omega

/-- A residual pair with degrees four and five is incompatible with the
six-mark incidence parity. -/
theorem six_t_parity_excludes_four_five {n : Nat} {G : SimpleGraph (Fin n)}
    (V W T : Finset (Fin n)) (u v : Fin n)
    (hVW : Disjoint V W) (hV : V.card = 6) (hT : T.card = 6)
    (hW : W = T ∪ {u, v}) (huT : u ∉ T) (hvT : v ∉ T) (huv : u ≠ v)
    (hLeaf : ∀ x ∈ V, bareContacts G W x = 1)
    (hDegree : ∀ t ∈ T, bareContacts G (V ∪ W) t = 3)
    (hu : bareContacts G (V ∪ W) u = 4)
    (hv : bareContacts G (V ∪ W) v = 5) : False := by
  have hEven := six_t_residual_high_degrees_even V W T u v hVW hV hT hW
    huT hvT huv hLeaf hDegree
  rcases hEven with ⟨k, hk⟩
  omega

end Erdos151.Order67
