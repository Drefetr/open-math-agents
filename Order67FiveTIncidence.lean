import Order67SixLeafAllTIncidence
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Incidence and parity profile for a five-mark case. -/

namespace Erdos151.Order67
open Finset SimpleGraph Classical

/-- The ambient high-incidence sum over W is the degree-three contribution
from five marked vertices plus the degrees of the three residual vertices. -/
theorem five_t_ambient_degree_sum {n : Nat} {G : SimpleGraph (Fin n)}
    (V W T : Finset (Fin n)) (u v z : Fin n)
    (hT : T.card = 5) (hW : W = T ∪ {u, v, z})
    (huT : u ∉ T) (hvT : v ∉ T) (hzT : z ∉ T)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hDegree : ∀ t ∈ T, bareContacts G (V ∪ W) t = 3) :
    (∑ w ∈ W, bareContacts G (V ∪ W) w) =
      15 + bareContacts G (V ∪ W) u + bareContacts G (V ∪ W) v +
        bareContacts G (V ∪ W) z := by
  let f : Fin n → Nat := fun x => bareContacts G (V ∪ W) x
  have hTsum : (∑ t ∈ T, f t) = 15 := by
    calc
      _ = ∑ _t ∈ T, (3 : Nat) := sum_congr rfl (fun t ht => hDegree t ht)
      _ = 15 := by simp [hT]
  have hDisj : Disjoint T ({u, v, z} : Finset (Fin n)) := by
    apply Finset.disjoint_left.mpr
    intro x hxT hxTriple
    simp only [mem_insert, mem_singleton] at hxTriple
    rcases hxTriple with rfl | rfl | rfl
    · exact huT hxT
    · exact hvT hxT
    · exact hzT hxT
  have hExpand : (∑ w ∈ W, f w) = (∑ t ∈ T, f t) + f u + f v + f z := by
    rw [hW, sum_union hDisj]
    simp [f, huv, huz, hvz] <;> omega
  rw [hExpand, hTsum]

/-- For six leaves of bare degree one into W, the bare graph on W obeys
`2E(W)=9+h(u)+h(v)+h(z)`, where each residual degree is into all highs. -/
theorem five_t_residual_high_degree_edge_equation {n : Nat} {G : SimpleGraph (Fin n)}
    (V W T : Finset (Fin n)) (u v z : Fin n)
    (hVW : Disjoint V W) (hV : V.card = 6) (hT : T.card = 5)
    (hW : W = T ∪ {u, v, z})
    (huT : u ∉ T) (hvT : v ∉ T) (hzT : z ∉ T)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hLeaf : ∀ x ∈ V, bareContacts G W x = 1)
    (hDegree : ∀ t ∈ T, bareContacts G (V ∪ W) t = 3) :
    2 * (sixLeafAllTBareGraph G W).edgeFinset.card =
      9 + bareContacts G (V ∪ W) u + bareContacts G (V ∪ W) v +
        bareContacts G (V ∪ W) z := by
  let H := V ∪ W
  have hAmbient := five_t_ambient_degree_sum V W T u v z hT hW
    huT hvT hzT huv huz hvz hDegree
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
      9 + bareContacts G (V ∪ W) u + bareContacts G (V ∪ W) v +
        bareContacts G (V ∪ W) z := by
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

/-- With residual degrees at most six, the five-mark projection has an odd
residual degree sum and at most thirteen bare edges; its bare graph is
triangle-free by the inherited no-common-neighbor property. -/
theorem five_t_bare_graph_profile {n : Nat} {G : SimpleGraph (Fin n)}
    (V W T : Finset (Fin n)) (u v z : Fin n)
    (hVW : Disjoint V W) (hV : V.card = 6) (hT : T.card = 5)
    (hW : W = T ∪ {u, v, z})
    (huT : u ∉ T) (hvT : v ∉ T) (hzT : z ∉ T)
    (huv : u ≠ v) (huz : u ≠ z) (hvz : v ≠ z)
    (hLeaf : ∀ x ∈ V, bareContacts G W x = 1)
    (hDegree : ∀ t ∈ T, bareContacts G (V ∪ W) t = 3)
    (hU : bareContacts G (V ∪ W) u ≤ 6)
    (hVres : bareContacts G (V ∪ W) v ≤ 6)
    (hZ : bareContacts G (V ∪ W) z ≤ 6) :
    Odd (bareContacts G (V ∪ W) u + bareContacts G (V ∪ W) v +
      bareContacts G (V ∪ W) z) ∧
    (sixLeafAllTBareGraph G W).edgeFinset.card ≤ 13 ∧
    (sixLeafAllTBareGraph G W).CliqueFree 3 := by
  have hEq := five_t_residual_high_degree_edge_equation V W T u v z hVW hV hT
    hW huT hvT hzT huv huz hvz hLeaf hDegree
  have hOdd : Odd (bareContacts G (V ∪ W) u + bareContacts G (V ∪ W) v +
      bareContacts G (V ∪ W) z) := by
    refine ⟨(sixLeafAllTBareGraph G W).edgeFinset.card - 5, ?_⟩
    omega
  have hEdges : (sixLeafAllTBareGraph G W).edgeFinset.card ≤ 13 := by
    omega
  exact ⟨hOdd, hEdges, six_leaf_all_t_graph_triangle_free G W⟩

end Erdos151.Order67
