import Order67Reduction

/-! Exact adjacencies in the bare-edge insertion used to extend a root. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem add_bare_edge_with_adjacencies {u v : Fin n} (hG : G.CliqueFree 4) (hNe : u ≠ v)
    (hNonadj : ¬ G.Adj u v) (hCommon : ¬ ∃ w, G.Adj u w ∧ G.Adj v w) :
    ∃ J : SimpleGraph (Fin n), J.CliqueFree 4 ∧ (∀ S, Safe J S → Safe G S) ∧
      (∀ a b, Bare G a b → Bare J a b) ∧ Bare J u v ∧
      (∀ a b, J.Adj a b ↔ G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  classical
  let J : SimpleGraph (Fin n) := {
    Adj := fun a b => G.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    symm.symm := by
      rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    loopless.irrefl := by
      rintro a (h | ⟨rfl, eq⟩ | ⟨rfl, eq⟩)
      · exact G.irrefl h
      · exact hNe eq
      · exact hNe eq.symm }
  have hOld : G ≤ J := fun _ _ h => Or.inl h
  have hNoCommonJ : ¬ ∃ w, J.Adj u w ∧ J.Adj v w := by
    rintro ⟨w, hu, hv⟩
    rcases hu with hu | ⟨_, rfl⟩ | ⟨eq, _⟩
    · rcases hv with hv | ⟨eq, _⟩ | ⟨_, rfl⟩
      · exact hCommon ⟨w, hu, hv⟩
      · exact hNe eq.symm
      · exact G.irrefl hu
    · exact J.irrefl hv
    · exact hNe eq
  have oldTriangleEdge {a b c} (hab : J.Adj a b) (hac : J.Adj a c) (hbc : J.Adj b c) :
      G.Adj a b := by
    rcases hab with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact (hNoCommonJ ⟨c, hac, hbc⟩).elim
    · exact (hNoCommonJ ⟨c, hbc, hac⟩).elim
  have hFreeJ : J.CliqueFree 4 := by
    intro T hT
    refine hG T ⟨?_, hT.card_eq⟩
    intro a ha b hb hne
    have hThird : ∃ c ∈ T, c ≠ a ∧ c ≠ b := by
      by_contra! h
      have hSub : T ⊆ {a, b} := by
        intro c hc
        by_cases eq : c = a
        · exact mem_insert.mpr (Or.inl eq)
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (h c hc eq)))
      have hCard := card_le_card hSub
      simp [hT.card_eq, hne] at hCard
    obtain ⟨c, hc, hca, hcb⟩ := hThird
    exact oldTriangleEdge (hT.isClique ha hb hne)
      (hT.isClique ha hc hca.symm) (hT.isClique hb hc hcb.symm)
  have hRetain (a b) (hAB : Bare G a b) : Bare J a b := by
    refine ⟨hOld hAB.1, ?_⟩
    rintro ⟨w, hwa, hwb⟩
    exact hAB.2 ⟨w, oldTriangleEdge hwa hwb (hOld hAB.1),
      oldTriangleEdge hwb hwa (hOld hAB.1.symm)⟩
  refine ⟨J, hFreeJ, ?_, hRetain, ?_, fun _ _ => Iff.rfl⟩
  · exact fun _ hS => ⟨fun a ha b hb c hc h => hS.1 a ha b hb c hc
        ⟨hOld h.1, hOld h.2.1, hOld h.2.2⟩,
      fun a ha b hb h => hS.2 a ha b hb (hRetain a b h)⟩
  · exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), fun ⟨w, hwu, hwv⟩ =>
      hNoCommonJ ⟨w, hwu.symm, hwv.symm⟩⟩

#print axioms add_bare_edge_with_adjacencies
end Erdos151.Order67
