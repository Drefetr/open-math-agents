import RootedColoringCount
import RootedCutColoring
import RootedSpokeExtension

namespace Erdos151.RootedColoring

private theorem triangle_cut_colors : ∀ a b c : Bool, ¬ (a = b ∧ b = c) →
    ¬ (decide (a ≠ b) = decide (b ≠ c) ∧ decide (b ≠ c) = decide (c ≠ a)) := by
  decide

/-- For a graph with at most 28 edges and maximum degree eight, the
seven-neighbor link extension permits a triangle edge coloring with every
edge incident to the specified root true (blue). -/
theorem exists_rooted_edge_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (root : V) (hG : G.CliqueFree 4)
    (hdegree : ∀ x, G.degree x ≤ 8) (hedges : G.edgeFinset.card ≤ 28)
    (hlink : LinkExtensionSeven) :
    ∃ color : V → V → Bool, GoodEdgeColoring G color ∧
      ∀ x, G.Adj root x → color root x = true := by
  classical
  suffices build : ∀ m (H : SimpleGraph V) [DecidableRel H.Adj],
      H.edgeFinset.card = m → H.CliqueFree 4 → (∀ x, H.degree x ≤ 8) →
      H.edgeFinset.card ≤ 28 →
      ∃ color : V → V → Bool, GoodEdgeColoring H color ∧
        ∀ x, H.Adj root x → color root x = true by
    exact build _ G rfl hG hdegree hedges
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H inst hcard hfree hmax hm
    by_cases hpeel : ∃ x, x ≠ root ∧ ¬ H.Adj root x ∧ 0 < H.degree x ∧ H.degree x ≤ 7
    · obtain ⟨x, hx, hnonadj, hpos, hsmall⟩ := hpeel
      have hle := H.deleteIncidenceSet_le x
      have hcardDelete := H.card_edgeFinset_deleteIncidenceSet x
      have hmpos := hpos.trans_le (H.degree_le_card_edgeFinset (v := x))
      have hlt : (H.deleteIncidenceSet x).edgeFinset.card < m := by omega
      obtain ⟨color, hcolor, hspokes⟩ := ih _ hlt (H.deleteIncidenceSet x) rfl
        (hfree.anti hle) (fun y => ((H.deleteIncidenceSet x).degree_le_of_le hle).trans (hmax y))
        (by omega)
      obtain ⟨restored, hgood, hagree⟩ :=
        exists_restore_color H x hfree hsmall hlink color hcolor
      refine ⟨restored, hgood, fun y hy => ?_⟩
      have hyne : y ≠ x := fun h => hnonadj (h ▸ hy)
      exact (hagree root y hx.symm hyne).trans
        (hspokes y (SimpleGraph.deleteIncidenceSet_adj.mpr ⟨hy, hx.symm, hyne⟩))
    · let outside := Finset.univ.filter fun x =>
        x ≠ root ∧ ¬ H.Adj root x ∧ 0 < H.degree x
      have houtside : ∀ x, x ∈ outside ↔ x ≠ root ∧ ¬ H.Adj root x ∧ ∃ y, H.Adj x y := by
        intro x
        simp [outside, H.degree_pos_iff_exists_adj]
      have houtdegree : ∀ x ∈ outside, H.degree x = 8 := by
        intro x hx
        obtain ⟨hne, hnonadj, hpos⟩ := (Finset.mem_filter.mp hx).2
        have hnot : ¬ H.degree x ≤ 7 := fun hsmall => hpeel ⟨x, hne, hnonadj, hpos, hsmall⟩
        exact le_antisymm (hmax x) (by omega)
      have hsmall := terminal_outside_card_le H root outside houtside houtdegree hm
      obtain ⟨side, hroot, hneighbors, hside⟩ := exists_terminal_side H root hfree outside
        houtside hsmall (hmax root) (fun x hx => (houtdegree x hx).ge)
      let color (a b : V) := decide (side a ≠ side b)
      refine ⟨color, ⟨?_, ?_⟩, ?_⟩
      · intro a b
        simp [color]
        exact eq_comm
      · intro a b c hab hbc hca
        exact triangle_cut_colors _ _ _ (hside hab hbc hca)
      · intro x hx
        simp [color, hroot, hneighbors x hx]

end Erdos151.RootedColoring
