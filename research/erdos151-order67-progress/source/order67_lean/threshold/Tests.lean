import order67_lean.threshold.Threshold

/-! Small examples and failure cases. No search or external certificates. -/

namespace Erdos151.Order67.Threshold.Tests

open Finset SimpleGraph Erdos151.RootedColoring

theorem zero_order : Erdos151.H 0 = 0 := Nat.eq_zero_of_le_zero (H_le 0)

theorem empty_witness :
    ∃ S, (⊥ : SimpleGraph (Fin 0)).IsNIndepSet 0 S := by
  simpa only [zero_order] using attainH (n := 0) ⊥ (cliqueFree_bot (by decide))

theorem isolated :
    Safe (⊥ : SimpleGraph (Fin 1)) univ ∧
      (⊥ : SimpleGraph (Fin 1)).cliqueTransversalNumber = 0 := by
  have hs : Safe (⊥ : SimpleGraph (Fin 1)) univ :=
    safe_of_isIndepSet (fun _ _ _ _ _ e => e)
  exact ⟨hs, Nat.eq_zero_of_le_zero
    ((exists_safe_iff_transversal_le (k := 1) (cliqueFree_bot (by decide)) le_rfl).mp
      ⟨univ, by simp, hs⟩)⟩

/-- On K₂ all edges are bare. Even a nonsymmetric function off the marks
retains the one edge in both directions, for either choice of colour. -/
theorem triangle_free_edge (b : Bool) :
    let J := kept (⊤ : SimpleGraph (Fin 2)) id ⊥ (fun i _ => decide (i = 0))
      (fun _ _ e => False.elim e) b
    J.CliqueFree 3 ∧ J.Adj 0 1 ∧ J.Adj 1 0 ∧ ¬ J.IsIndepSet (univ : Finset (Fin 2)) := by
  intro J
  have e : J.Adj 0 1 := Or.inl (by
    simp only [Bare, id, top_adj]
    decide)
  refine ⟨?_, e, e.symm, fun hi => hi (mem_univ _) (mem_univ _) e.ne e⟩
  intro S hS
  have h := card_le_univ S
  rw [hS.card_eq, Fintype.card_fin] at h
  exact (by decide : ¬ 3 ≤ 2) h

def split (x y : Fin 3) := decide (x = 0 ∨ y = 0)

theorem labels : Marks (⊤ : SimpleGraph (Fin 3)) id ⊤ := by
  simp only [Marks, Bare, id, top_adj]
  decide

theorem split_good : GoodEdgeColoring (⊤ : SimpleGraph (Fin 3)) split := by
  simp only [GoodEdgeColoring, top_adj, split]
  decide

theorem monochrome_fails :
    ¬ GoodEdgeColoring (⊤ : SimpleGraph (Fin 3)) (fun _ _ => true) :=
  fun h => h.2 0 1 2 (by simp) (by simp) (by simp) ⟨rfl, rfl⟩

theorem split_comparison :
    let J := kept (⊤ : SimpleGraph (Fin 3)) id ⊤ split (fun x y _ => split_good.1 x y) true
    J.CliqueFree 3 ∧ J.Adj 0 1 ∧ ¬ J.Adj 1 2 ∧ Safe (⊤ : SimpleGraph (Fin 3)) {1, 2} := by
  intro J
  have miss : ¬ J.Adj 1 2 := by
    rintro (bare | h)
    · exact bare.2 ⟨0, by simp, by simp⟩
    · exact (by decide : split 1 2 ≠ true) h.2
  refine ⟨kept_triangle_free labels split_good (fun x y _ => split_good.1 x y) true, Or.inr ⟨by simp, rfl⟩, miss, ?_⟩
  have hi : J.IsIndepSet ({1, 2} : Finset (Fin 3)) := by
    intro x hx y hy ne e
    simp only [Finset.mem_coe, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact ne rfl
    · exact miss e
    · exact miss e.symm
    · exact ne rfl
  simpa only [Finset.image_id] using
    kept_safe labels split_good (fun x y _ => split_good.1 x y) true {1, 2} hi

/-- The triangle witness at 0 is outside the restriction to 1 and 2. -/
theorem inherited_pair :
    let f : Fin 2 → Fin 3 := Fin.succ
    Marks ⊤ f ⊤ ∧ ¬ (kept ⊤ f ⊤ (fun _ _ => false) (fun _ _ _ => rfl) true).Adj 0 1 := by
  intro f
  constructor
  · simp only [Marks, f, top_adj, Bare]
    decide
  · rintro (h | h)
    · exact h.2 ⟨0, by decide, by decide⟩
    · exact Bool.false_ne_true h.2

end Erdos151.Order67.Threshold.Tests
