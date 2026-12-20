import order67_lean.lower33.Lower33

/-! In a square triangle assignment, the third vertex is a successor
at both ends of an edge. No nonempty partial signing can give every
signed edge an opposite sign in its assigned triangle. -/
namespace Erdos151.Order67.LowerDensity
open Reduction Exterior41

structure Arrows (Q : Host) where
  f : V → V → V
  symm : ∀ x y, f x y = f y x
  step : ∀ x y, Q.adj x y → Q.adj x (f x y)
  ban : ∀ s : Sign V, SymmetricSign s → (∀ ⦃x y b⦄, s x y = some b → Q.adj x y) →
    (∃ x y b, s x y = some b) →
    (∀ x y b, s x y = some b → s x (f x y) = some (!b) ∨ s y (f x y) = some (!b)) → False

variable {Q : Host}

theorem Arrows.banStar (a : Arrows Q) (x : V) (c : V → Option Bool)
    (adj : ∀ u b, c u = some b → Q.adj x u) (nonempty : ∃ u b, c u = some b)
    (opp : ∀ u b, c u = some b → c (a.f x u) = some (!b)) : False := by
  let s : Sign V := fun i j => if i = x then c j else if j = x then c i else none
  have sym : SymmetricSign s := by
    intro i j
    by_cases h : i = x <;> by_cases g : j = x <;> simp [s,h,g]
  have edge (i j b) (h : s i j = some b) : i = x ∧ c j = some b ∨ j = x ∧ c i = some b := by
    by_cases hi : i = x
    · exact .inl ⟨hi,by simpa [s,hi] using h⟩
    by_cases hj : j = x
    · exact .inr ⟨hj,by simpa [s,hi,hj] using h⟩
    simp [s,hi,hj] at h
  obtain ⟨u,b,e⟩ := nonempty
  refine a.ban s sym ?_ ⟨x,u,b,by simp [s,e]⟩ ?_
  · intro i j d h
    rcases edge i j d h with ⟨rfl,h'⟩ | ⟨rfl,h'⟩
    · exact adj _ _ h'
    · exact Q.symm (adj _ _ h')
  · intro i j d h
    rcases edge i j d h with ⟨rfl,h'⟩ | ⟨rfl,h'⟩
    · exact .inl (by simp [s,opp _ _ h'])
    · rw [a.symm]
      exact .inr (by simp [s,opp _ _ h'])

end Erdos151.Order67.LowerDensity
