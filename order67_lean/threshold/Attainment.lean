import Order67Reduction

/-! Attainment for the natural-number supremum in the upstream definition. -/

namespace Erdos151.Order67.Threshold

open Finset SimpleGraph

/-- The defining set of `Erdos151.H n`, including at n = 0. -/
def sizes (n : ℕ) : Set ℕ :=
  {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ S, G.IsNIndepSet k S}

theorem zero_mem_sizes (n : ℕ) : 0 ∈ sizes n := by
  intro G _
  exact ⟨∅, by simp [isNIndepSet_iff, IsIndepSet]⟩

theorem sizes_le {n k : ℕ} (hk : k ∈ sizes n) : k ≤ n := by
  obtain ⟨S, hS⟩ := hk ⊥ (cliqueFree_bot (by decide))
  rw [← hS.card_eq]
  simpa using card_le_univ S

theorem H_mem_sizes (n : ℕ) : Erdos151.H n ∈ sizes n :=
  Nat.sSup_mem (s := sizes n) ⟨0, zero_mem_sizes n⟩ ⟨n, fun _ hk => sizes_le hk⟩

theorem attainH {n : ℕ} (G : SimpleGraph (Fin n)) (h3 : G.CliqueFree 3) :
    ∃ S, G.IsNIndepSet (Erdos151.H n) S :=
  H_mem_sizes n G h3

theorem H_le (n : ℕ) : Erdos151.H n ≤ n := sizes_le (H_mem_sizes n)

end Erdos151.Order67.Threshold
