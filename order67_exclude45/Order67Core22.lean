import Std

/- Edge-colouring extension and residual arithmetic for the 22-active-vertex
   core argument. Red is represented by a proposition. No enumeration is
   imported. -/
namespace Order67Core22

variable {V : Type}
def Good (E red : V → V → Prop) : Prop :=
  (∀ x y, red x y → red y x) ∧
  ∀ x y z, E x y → E y z → E z x →
    ¬ ((red x y ↔ red y z) ∧ (red y z ↔ red z x))

/-- R is the residual set. The complement has only pivot triangles.
A missing arrow is encoded by choosing a non-neighbour as head.
The last premise states that no actual outside row realizes a conflict.
This is the same extension theorem as for order 21; it has no dependence
on the number of active vertices. -/
theorem extend (E : V → V → Prop) (sym : ∀ x y, E x y → E y x)
    (R : V → Prop) (v : V) (p : V → V)
    (_pivot : ¬ R v) (miss : ∀ x, R x → ¬ E x v)
    (rest : ∀ x y z, ¬ R x → ¬ R y → ¬ R z → E x y → E y z → E z x →
      x = v ∨ y = v ∨ z = v)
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
    else if R y then ¬ (E y (p y) ∧ E (p y) x) else (x = v ∨ y = v)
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
    have ny : y ≠ v := fun e => miss x hx (e ▸ a)
    have nz : z ≠ v := fun e => miss x hx (e ▸ sym _ _ c)
    simp only [red,hx,hy,hz,if_true,if_false,ny,nz,false_or,iff_false,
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
  · have irr (t : V) (e : E t t) : False := noFour t t t t e e e e e e
    have ne : x ≠ y := fun h => irr y (h ▸ a)
    have nf : y ≠ z := fun h => irr z (h ▸ b)
    have ng : z ≠ x := fun h => irr x (h ▸ c)
    simp only [ok, red, hx,hy,hz,if_false]
    have h := rest x y z hx hy hz a b c
    grind

/-- General residual identity for a degree-nine pivot with all degrees eight
or nine. `N` is the active order, `b` the number of degree-nine vertices,
`s` the number of degree-nine neighbours of the pivot in its nine-element
neighbourhood `S`, `t` the number of edges inside `S`, and `e` the number of
edges in the residual set `R` of size `N-10`.

Degree sum: `2m = 8N + b`.
Partition: `e + 72 + s = m + t` (the sum of degrees on `S` is `72+s`,
counts the nine pivot edges, twice the `t` edges inside `S`, and the cross
edges). -/
theorem residualEdges (N b s t m e : Nat)
    (degrees : 2*m = 8*N + b) (partition : e + 72 + s = m + t) :
    2*e + 2*s + 144 = 8*N + b + 2*t := by
  omega

/-- The order-22 specialisation. -/
theorem residualEdges22 (b s t m e : Nat)
    (degrees : 2*m = 176 + b) (partition : e + 72 + s = m + t) :
    2*e + 2*s = 32 + b + 2*t := by
  omega

/-- The order-22 edge count `e = 16 + b/2 + t - s` when `b` is even,
written without natural subtraction. -/
theorem residualEdgesEven (b s t e c : Nat) (even : b = 2*c)
    (identity : e + s = 16 + c + t) :
    2*e + 2*s = 32 + b + 2*t := by
  omega

#print axioms extend
#print axioms residualEdges
#print axioms residualEdges22
#print axioms residualEdgesEven
end Order67Core22
