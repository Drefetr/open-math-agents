import HostPrice

/-! The marker matching and root surplus on the full unsigned graph. -/
namespace Price58.R6
open Walk Finset Sum

variable {X Y U : Type} [Fintype X] [DecidableEq U] {n : ℕ}
  (G : Graph (U ⊕ Fin 3)) (f : X ↪ U)

/-- Match the entire core, including roots, into the first summand of the markers. -/
theorem markerCap75
    (w : ((X ⊕ Fin 3) ⊕ (Fin 3 × Fin n)) ↪ U)
    (bare : ∀ t : X ⊕ Fin 3, Bare G (Sum.map f id t) (inl (w (inl t)))) :
    ∀ s, Safe G s → s ⊆ (univ.map f ∪ univ.map w).disjSum univ →
      s.card ≤ (univ.map w).card := by
  let M := (univ.map f).disjSum (univ : Finset (Fin 3))
  let W := (univ.map w).disjSum (∅ : Finset (Fin 3))
  let b : X ⊕ Fin 3 → U ⊕ Fin 3 := Sum.map f id
  let g := Function.invFun b
  have undo (x) (hx : x ∈ M) : b (g x) = x := by
    apply Function.invFun_eq
    cases x with
    | inl u =>
      obtain ⟨x, -, rfl⟩ := mem_map.mp (inl_mem_disjSum.mp hx)
      exact ⟨inl x, rfl⟩
    | inr a => exact ⟨inr a, rfl⟩
  let m : U ⊕ Fin 3 → U ⊕ Fin 3 := fun x => inl (w (inl (g x)))
  have matchM (x) (hx : x ∈ M) : m x ∈ W ∧ Bare G x (m x) := by
    refine ⟨inl_mem_disjSum.mpr (mem_map.mpr ⟨_,mem_univ _,rfl⟩), ?_⟩
    have h : Bare G (b (g x)) (m x) := bare (g x)
    rwa [undo x hx] at h
  have inj : Set.InjOn m M := by
    intro x hx y hy e
    have eq : g x = g y := inl.inj (w.injective (inl.inj e))
    exact (undo x hx).symm.trans ((congrArg b eq).trans (undo y hy))
  intro s hs sub
  have inc : s ⊆ M ∪ W := by
    intro z hz
    have h := sub hz
    cases z with
    | inl u =>
      rcases mem_union.mp (inl_mem_disjSum.mp h) with a|a
      · exact mem_union_left _ (inl_mem_disjSum.mpr a)
      · exact mem_union_right _ (inl_mem_disjSum.mpr a)
    | inr a => exact mem_union_left _ (inr_mem_disjSum.mpr (mem_univ _))
  simpa only [W, card_disjSum, card_empty, add_zero] using marker_safe G m matchM inj s hs inc

/-- The second marker summand supplies the strict surplus. A nonroot can
see at most the whole core, all private points and its own matched marker. -/
theorem surplus75 [Fintype Y] [Fintype U] (p : Y ↪ U)
    (w : ((X ⊕ Fin 3) ⊕ (Fin 3 × Fin n)) ↪ U)
    (size : Fintype.card X + Fintype.card Y + 4 + 3 * (Fintype.card X + 3) < n)
    (upper : ∀ x z, G.adj (inl (f x)) z →
      z ∈ (univ.map f ∪ univ.map p ∪ {w (inl (inl x))}).disjSum univ)
    (lower : ∀ a j, Bare G (inr a) (inl (w (inr (a,j))))) :
    ∀ x ∈ roots U, ∀ y ∈ (univ.map f).disjSum univ, y ∉ roots U →
      bareCount G univ y + 3 * (((univ.map f).disjSum (univ : Finset (Fin 3))).card - 1) <
        bareCount G univ x := by
  classical
  rintro (u|a) ha
  · exact False.elim (left_old u ha)
  rintro (y|b) hy out
  · obtain ⟨x, -, rfl⟩ := mem_map.mp (inl_mem_disjSum.mp hy)
    have hi : bareCount G univ (inl (f x)) ≤ Fintype.card X + Fintype.card Y + 4 := by
      let A := univ.map f ∪ univ.map p
      let B : Finset U := {w (inl (inl x))}
      have inc : univ.filter (Bare G (inl (f x))) ⊆
          (A ∪ B).disjSum (univ : Finset (Fin 3)) :=
        fun z hz => upper x z (mem_filter.mp hz).2.1
      refine (card_le_card inc).trans ?_
      have h₁ : A.card ≤ Fintype.card X + Fintype.card Y := by
        simpa only [card_map, card_univ] using card_union_le (univ.map f) (univ.map p)
      have h₂ := card_union_le A B
      have h₃ : B.card = 1 := card_singleton _
      rw [card_disjSum, card_univ, Fintype.card_fin]
      omega
    have lo : n ≤ bareCount G univ (inr a) := by
      let e : Fin n ↪ U ⊕ Fin 3 := {
        toFun := fun j => inl (w (inr (a,j)))
        inj' := fun _ _ eq => congrArg Prod.snd (inr.inj (w.injective (inl.inj eq)))
      }
      have inc : univ.map e ⊆ univ.filter (Bare G (inr a)) := by
        intro z hz
        obtain ⟨j, -, rfl⟩ := mem_map.mp hz
        exact mem_filter.mpr ⟨mem_univ _,lower a j⟩
      simpa only [card_map, card_univ, Fintype.card_fin, bareCount] using card_le_card inc
    rw [card_disjSum, card_map, card_univ, card_univ, Fintype.card_fin]
    omega
  · exact False.elim (out (right_root b))

end Price58.R6
