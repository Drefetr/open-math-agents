import order67_lean.lowerdensity.Arrows

/-! Two stars may both carry partial signs. They agree on their shared
edge. A signed edge can be discharged by its same-star successor or by
an edge in the other star. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41

variable {Q : Host}

theorem Arrows.twoStars (a : Arrows Q) {x y : V} (ne : x ≠ y) (u v : V → Option Bool)
    (compat : u y = v x)
    (su : ∀ z b, u z = some b → Q.adj x z) (sv : ∀ z b, v z = some b → Q.adj y z)
    (hit : ∃ z b, u z = some b)
    (ru : ∀ z b, u z = some b → u (a.f x z) = some (!b) ∨
      (a.f x z = y ∧ v z = some (!b)) ∨ (z = y ∧ v (a.f x z) = some (!b)))
    (rv : ∀ z b, v z = some b → v (a.f y z) = some (!b) ∨
      (a.f y z = x ∧ u z = some (!b)) ∨ (z = x ∧ u (a.f y z) = some (!b))) : False := by
  let s : Sign V := fun i j =>
    if i = x then u j else if j = x then u i else
    if i = y then v j else if j = y then v i else none
  have sym : SymmetricSign s := by
    intro i j
    by_cases ix : i = x
    · subst i
      by_cases jx : j = x <;> simp [s,jx]
    by_cases jx : j = x
    · subst j
      simp [s,ix]
    by_cases iy : i = y <;> by_cases jy : j = y <;> simp [s,ix,jx,iy,jy]
  have sx (z) : s x z = u z := by simp [s]
  have sy (z) : s y z = v z := by
    by_cases h : z = x <;> simp [s,Ne.symm ne,h,compat]
  have which {i j b} (h : s i j = some b) :
      (i = x ∧ u j = some b) ∨ (j = x ∧ u i = some b) ∨
      (i = y ∧ v j = some b) ∨ (j = y ∧ v i = some b) := by
    unfold s at h
    split at h
    · exact .inl ⟨by assumption,h⟩
    split at h
    · exact .inr (.inl ⟨by assumption,h⟩)
    split at h
    · exact .inr (.inr (.inl ⟨by assumption,h⟩))
    split at h
    · exact .inr (.inr (.inr ⟨by assumption,h⟩))
    contradiction
  have left (z b) (h : u z = some b) :
      s x (a.f x z) = some (!b) ∨ s z (a.f x z) = some (!b) := by
    rw [sx]
    rcases ru z b h with h|⟨eq,h⟩|⟨rfl,h⟩
    · exact .inl h
    · right
      rw [eq,sym,sy,h]
    · right
      rw [sy,h]
  have right (z b) (h : v z = some b) :
      s y (a.f y z) = some (!b) ∨ s z (a.f y z) = some (!b) := by
    rw [sy]
    rcases rv z b h with h|⟨eq,h⟩|⟨rfl,h⟩
    · exact .inl h
    · right
      rw [eq,sym,sx,h]
    · right
      rw [sx,h]
  apply a.ban s sym
  · intro i j b hitEdge
    rcases which hitEdge with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · exact su _ _ h
    · exact Q.symm (su _ _ h)
    · exact sv _ _ h
    · exact Q.symm (sv _ _ h)
  · obtain ⟨z,b,h⟩ := hit
    exact ⟨x,z,b,(sx z).trans h⟩
  · intro i j b hitEdge
    rcases which hitEdge with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
    · exact left _ _ h
    · rw [a.symm]
      exact Or.symm (left _ _ h)
    · exact right _ _ h
    · rw [a.symm]
      exact Or.symm (right _ _ h)

/-- It is enough to check the shared edge once, even when it is unsigned. -/
theorem Arrows.forbidPair (a : Arrows Q) {x y : V} (ne : x ≠ y) (u v : V → Option Bool)
    (compat : u y = v x)
    (su : ∀ z b, u z = some b → Q.adj x z) (sv : ∀ z b, v z = some b → Q.adj y z)
    (hit : ∃ z b, u z = some b)
    (common : ∀ b, u y = some b → u (a.f x y) = some (!b) ∨ v (a.f y x) = some (!b))
    (ru : ∀ z b, z ≠ y → u z = some b → u (a.f x z) = some (!b) ∨
      (a.f x z = y ∧ v z = some (!b)))
    (rv : ∀ z b, z ≠ x → v z = some b → v (a.f y z) = some (!b) ∨
      (a.f y z = x ∧ u z = some (!b))) : False := by
  apply a.twoStars ne u v compat su sv hit
  · intro z b h
    by_cases eq : z = y
    · subst z
      rcases common b h with t|t
      · exact .inl t
      · rw [a.symm] at t
        exact .inr (.inr ⟨rfl,t⟩)
    exact (ru z b eq h).imp_right Or.inl
  · intro z b h
    by_cases eq : z = x
    · subst z
      rcases common b (compat.trans h) with t|t
      · rw [a.symm] at t
        exact .inr (.inr ⟨rfl,t⟩)
      · exact .inl t
    exact (rv z b eq h).imp_right Or.inl

end Erdos151.Order67.LowerDensity
