import Order67ThirteenHighElevenRootedNineSevenArrayLuna

namespace Erdos151.Order67

open scoped Classical

theorem exists_perm_send_pair_to_root (a b : Fin 6) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 6), σ a = 0 ∧ σ b = 1 := by
  let σ₁ : Equiv.Perm (Fin 6) := Equiv.swap a 0
  have hb₀ : σ₁ b ≠ 0 := by
    intro h
    have heq : σ₁ b = σ₁ a := by simpa [σ₁] using h
    exact hab.symm (σ₁.injective heq)
  let σ₂ : Equiv.Perm (Fin 6) := Equiv.swap (σ₁ b) 1
  let σ : Equiv.Perm (Fin 6) := σ₁.trans σ₂
  refine ⟨σ, ?_, ?_⟩
  · change σ₂ (σ₁ a) = 0
    rw [show σ₁ a = 0 by simp [σ₁]]
    exact Equiv.swap_apply_of_ne_of_ne hb₀.symm (by decide)
  · change σ₂ (σ₁ b) = 1
    exact Equiv.swap_apply_left _ _

theorem normalize_rooted_row_profile
    (rows : Fin 7 → Finset (Fin 6)) (i₀ : Fin 7) (a b : Fin 6)
    (hab : a ≠ b) (hroot : rows i₀ = ({a, b} : Finset (Fin 6))) :
    ∃ σ : Equiv.Perm (Fin 6),
      σ a = 0 ∧ σ b = 1 ∧
      ∃ rows' : Fin 7 → Finset (Fin 6),
        rows' i₀ = ({0, 1} : Finset (Fin 6)) ∧
        (∀ i, (rows' i).card = (rows i).card) ∧
        (∀ j, (∑ i : Fin 7, if j ∈ rows' i then 1 else 0) =
          ∑ i : Fin 7, if σ.symm j ∈ rows i then 1 else 0) := by
  obtain ⟨σ, hσa, hσb⟩ := exists_perm_send_pair_to_root a b hab
  let rows' : Fin 7 → Finset (Fin 6) := fun i => (rows i).map σ.toEmbedding
  refine ⟨σ, hσa, hσb, rows', ?_, ?_, ?_⟩
  · simp [rows', hroot, hσa, hσb]
  · intro i
    simp [rows']
  · intro j
    apply Finset.sum_congr rfl
    intro i hi
    have hmem : j ∈ rows' i ↔ σ.symm j ∈ rows i := by
      simp [rows', Finset.mem_map]
    simp only [hmem]

#print axioms normalize_rooted_row_profile

#print axioms exists_perm_send_pair_to_root

end Erdos151.Order67
