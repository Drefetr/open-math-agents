import RootedColoringCertified

open Finset
open scoped BigOperators

namespace Erdos151.RootedColoring

/-- At maximum degree seven, every active nonneighbor can be peeled.
The closed root neighborhood then has at most 28 edges. -/
theorem exists_rooted_edge_coloring_degree_seven {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) (hG : G.CliqueFree 4)
    (hdeg : ∀ x, G.degree x ≤ 7) :
    ∃ color : V → V → Bool, GoodEdgeColoring G color ∧
      ∀ x, G.Adj root x → color root x = true := by
  classical
  suffices build : ∀ m (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m → H.CliqueFree 4 → (∀ x, H.degree x ≤ 7) →
      ∃ color : V → V → Bool, GoodEdgeColoring H color ∧
        ∀ x, H.Adj root x → color root x = true by
    exact build _ G rfl hG hdeg
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H inst hcard hfree hmax
    by_cases hpeel : ∃ x, x ≠ root ∧ ¬ H.Adj root x ∧ 0 < H.degree x
    · obtain ⟨x, hne, hnonadj, hpos⟩ := hpeel
      have hle := H.deleteIncidenceSet_le x
      have hcardDelete := H.card_edgeFinset_deleteIncidenceSet x
      have hmpos := hpos.trans_le (H.degree_le_card_edgeFinset (v := x))
      have hlt : (H.deleteIncidenceSet x).edgeFinset.card < m := by omega
      obtain ⟨color, hgood, hspokes⟩ := ih _ hlt (H.deleteIncidenceSet x) rfl
        (hfree.anti hle) (fun y => ((H.deleteIncidenceSet x).degree_le_of_le hle).trans (hmax y))
      obtain ⟨restored, hrestore, hagree⟩ := exists_restore_color H x hfree (hmax x)
        Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7 color hgood
      refine ⟨restored, hrestore, fun y hy => ?_⟩
      have hyne : y ≠ x := fun h => hnonadj (h ▸ hy)
      exact (hagree root y hne.symm hyne).trans
        (hspokes y (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hy, hne.symm, hyne⟩))
    · let closed := insert root (H.neighborFinset root)
      have hclosed : closed.card ≤ 8 := by
        have hh := hmax root
        simp [closed, card_insert_of_notMem, H.card_neighborFinset_eq_degree]
        omega
      have hsum_eq : (∑ x ∈ closed, H.degree x) = ∑ x : V, H.degree x := by
        refine sum_subset (subset_univ _) ?_
        intro x _ hx
        by_contra! hpos
        apply hpeel
        refine ⟨x, fun eq => hx (mem_insert.mpr (Or.inl eq)), ?_, by omega⟩
        exact fun hadj => hx (mem_insert.mpr (Or.inr ((H.mem_neighborFinset root x).mpr hadj)))
      have hsum : (∑ x ∈ closed, H.degree x) ≤ 7 * closed.card := by
        calc
          _ ≤ ∑ _x ∈ closed, 7 := sum_le_sum (fun x _ => hmax x)
          _ = _ := by simp [Nat.mul_comm]
      rw [hsum_eq, H.sum_degrees_eq_twice_card_edges] at hsum
      exact exists_rooted_edge_coloring_certified H root hfree
        (fun x => (hmax x).trans (by decide)) (by omega)

end Erdos151.RootedColoring
