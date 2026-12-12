import Order67ThirteenHighTenJointCounts

/-! Nonbare ordinary neighbours in the mixed-probe construction. -/
namespace Erdos151.Order67.RankTenJoint

open Finset SimpleGraph
open ManyHigh (bareRow)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {x y : Fin 67}

private theorem flipBare (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm,fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩

theorem independent_bare_row_with_extras (hK : G.IsIndepSet K)
    (hExtra : ∀ y ∈ K, G.Adj x y ∧ ¬ Bare G x y) :
    G.IsIndepSet (bareRow G x ∪ K : Finset (Fin 67)) ∧ Disjoint (bareRow G x) K := by
  have hRow : G.IsIndepSet (bareRow G x) := bareNeighbors_independent G univ x
  have hDis : Disjoint (bareRow G x) K := Finset.disjoint_left.mpr (fun y hyR hyK =>
    (hExtra y hyK).2 (mem_filter.mp hyR).2)
  refine ⟨?_,hDis⟩
  intro a ha b hb hne hab
  rcases mem_union.mp ha with haR | haK <;> rcases mem_union.mp hb with hbR | hbK
  · exact hRow haR hbR hne hab
  · exact (mem_filter.mp haR).2.2 ⟨b,(hExtra b hbK).1.symm,hab.symm⟩
  · exact (mem_filter.mp hbR).2.2 ⟨a,(hExtra a haK).1.symm,hab⟩
  · exact hK haK hbK hne hab

theorem nonbare_neighbor_impure_degree (hxy : G.Adj x y) (hn : ¬ Bare G x y) :
    ¬ PureAt G y ∧ bareDegree G y + 2 ≤ G.degree y := by
  have hyx : ¬ Bare G y x := fun h => hn (flipBare h)
  refine ⟨fun h => hyx (h x hxy.symm),?_⟩
  have hex : ∃ z, G.Adj x z ∧ G.Adj y z := by
    by_contra! hc
    exact hn ⟨hxy,fun ⟨z,hzx,hzy⟩ => hc z hzx.symm hzy.symm⟩
  obtain ⟨z,hxz,hyz⟩ := hex
  have hz : ¬ Bare G y z := fun hb => hb.2 ⟨x,hxy,hxz⟩
  have hxRow : x ∉ bareRow G y := fun h => hyx (mem_filter.mp h).2
  have hzRow : z ∉ bareRow G y := fun h => hz (mem_filter.mp h).2
  have hzx : z ≠ x := hxz.ne.symm
  have hRowY : insert z (insert x (bareRow G y)) ⊆ G.neighborFinset y := by
    intro a ha
    apply (G.mem_neighborFinset y a).mpr
    rcases mem_insert.mp ha with rfl | ha
    · exact hyz
    · rcases mem_insert.mp ha with rfl | ha
      · exact hxy.symm
      · exact (mem_filter.mp ha).2.1
  have hCard := card_le_card hRowY
  rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim hzx hzRow),
    card_insert_of_notMem hxRow,G.card_neighborFinset_eq_degree] at hCard
  exact hCard

theorem no_common_bare_neighbor_of_extra (hxy : G.Adj x y) :
    ∀ z ∈ H, Bare G x z → ¬ Bare G y z := by
  intro z _ hxz hyz
  exact hxz.2 ⟨y,hxy.symm,hyz.1⟩

#print axioms independent_bare_row_with_extras
#print axioms nonbare_neighbor_impure_degree
#print axioms no_common_bare_neighbor_of_extra
end Erdos151.Order67.RankTenJoint
