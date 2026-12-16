import Std

/- Pivot-free form of the extension theorem, adapted from Order67Core22. -/
namespace Order67Exchange

variable {V : Type}
def Good (E red : V → V → Prop) : Prop :=
  (∀ x y, red x y → red y x) ∧
  ∀ x y z, E x y → E y z → E z x →
    ¬ ((red x y ↔ red y z) ∧ (red y z ↔ red z x))

theorem extend (E : V → V → Prop) (sym : ∀ x y, E x y → E y x)
    (R : V → Prop) (p : V → V)
    (rest : ∀ x y z, ¬ R x → ¬ R y → ¬ R z → E x y → E y z → E z x →
      False)
    (noFour : ∀ x y z t, E x y → E y z → E z x → E t x → E t y → E t z → False)
    (inside : ∀ x y z, R x → R y → R z → E x y → E y z → E z x →
      ¬ (((p x = y ∨ p y = x) ↔ (p y = z ∨ p z = y)) ∧
         ((p y = z ∨ p z = y) ↔ (p z = x ∨ p x = z))))
    (safe : ∀ x y z, R x → R y → ¬ R z → E x y → E y z → E z x →
      E x (p x) → E (p x) z → E y (p y) → E (p y) z → p x = y ∨ p y = x) :
    ∃ red, Good E red := by
  classical
  let red := fun x y => if R x then
      (if R y then (p x = y ∨ p y = x) else ¬ (E x (p x) ∧ E (p x) y))
    else if R y then ¬ (E y (p y) ∧ E (p y) x) else False
  have flip (x y : V) : red x y ↔ red y x := by
    by_cases hx : R x <;> by_cases hy : R y <;> simp [red,hx,hy,or_comm]
  let ok := fun x y z => ¬ ((red x y ↔ red y z) ∧ (red y z ↔ red z x))
  have rot (x y z : V) (h : ok y z x) : ok x y z := by
    intro bad
    exact h ⟨bad.2, (bad.1.trans bad.2).symm⟩
  have two (x y z : V) (hx : R x) (hy : R y) (hz : ¬ R z)
      (a : E x y) (b : E y z) (c : E z x) : ok x y z := by
    intro bad
    simp only [red,hx,hy,hz,if_true,if_false] at bad
    by_cases r : p x = y ∨ p y = x
    · have ry := bad.1.mp r
      have rx := bad.2.mp ry
      rcases r with u|u
      · exact rx (by rw [u]; exact ⟨a,b⟩)
      · exact ry (by rw [u]; exact ⟨sym _ _ a,sym _ _ c⟩)
    · obtain ⟨h₁,h₂⟩ := (Classical.byContradiction
        (fun h => r (bad.1.mpr (bad.2.mpr h))) : E x (p x) ∧ E (p x) z)
      obtain ⟨h₃,h₄⟩ := (Classical.byContradiction
        (fun h => r (bad.1.mpr h)) : E y (p y) ∧ E (p y) z)
      exact r (safe x y z hx hy hz a b c h₁ h₂ h₃ h₄)
  have one (x y z : V) (hx : R x) (hy : ¬ R y) (hz : ¬ R z)
      (a : E x y) (b : E y z) (c : E z x) : ok x y z := by
    intro bad
    simp only [red,hx,hy,hz,if_true,if_false,iff_false,
      false_iff] at bad
    have u := Classical.byContradiction bad.1
    have w := Classical.byContradiction bad.2
    exact noFour x y z (p x) a b c (sym _ _ u.1) u.2 w.2
  refine ⟨red, fun x y => (flip x y).mp, ?_⟩
  intro x y z a b c
  change ok x y z
  by_cases hx : R x <;> by_cases hy : R y <;> by_cases hz : R z
  · simpa only [ok,red,hx,hy,hz,if_true] using inside x y z hx hy hz a b c
  · exact two x y z hx hy hz a b c
  · exact rot _ _ _ (rot _ _ _ (two z x y hz hx hy c a b))
  · exact one x y z hx hy hz a b c
  · exact rot _ _ _ (two y z x hy hz hx b c a)
  · exact rot _ _ _ (one y z x hy hz hx b c a)
  · exact rot _ _ _ (rot _ _ _ (one z x y hz hx hy c a b))
  · exact (rest x y z hx hy hz a b c).elim

theorem packing {d good rows : Nat} (degree : d + rows ≤ 9)
    (forced : good ≤ rows) (excess : good > 9 - d) : False := by omega

#print axioms extend
#print axioms packing
end Order67Exchange
