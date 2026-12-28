import Star

/-!
Coincidence of two spoke certificates. Their common set may use any
vertices of T, even outside both links. The second completion need only
be a candidate and need not satisfy either system of spoke rules.
-/

namespace Erdos151.RamseyRelative.DegreeThree

variable {V : Type} {G H : V → V → Prop} {F T X I : V → Prop}
  {v w w' : V} {m : (V → Prop) → Nat} {b : Nat}

/-- Glue two safe extensions along v and I. No forbidden edge or
    triangle can use both new endpoints as they are nonadjacent. -/
theorem coincide_safe (g : Host G) (side : Side G H F)
    (sub : Inside T F) (fv : F v) (away : ∀ u, T u → ¬ H v u)
    (vw : Marked G v w) (vw' : Marked G v w') (apart : ¬ G w w')
    (rules : StarRules G H T v w X) (rules' : StarRules G H T v w' X)
    (st : Inside I T) (ind : Independent H I) (miss : Apart I X) :
    Safe G (Insert w (Insert w' (Insert v I))) := by
  have l := star_safe g side sub fv vw away rules I st ind miss
  have r := star_safe g side sub fv vw' away rules' I st ind miss
  have embed (z u : V) (hu : Insert v I u) : Insert v (Insert z I) u := by
    cases hu with
    | inl e => exact Or.inl e
    | inr h => exact Or.inr (Or.inr h)
  have base : Safe G (Insert v I) := by
    constructor
    · exact fun a c ha hc => l.1 a c (embed w a ha) (embed w c hc)
    · exact fun a c d ha hc hd => l.2 a c d (embed w a ha) (embed w c hc) (embed w d hd)
  have lw : Insert v (Insert w I) w := Or.inr (Or.inl rfl)
  have rightMem : Insert v (Insert w' I) w' := Or.inr (Or.inl rfl)
  refine safe_pair g w w' base (fun e => False.elim (apart e)) ?_ ?_ ?_ ?_ ?_
  · exact fun u hu => l.1 w u lw (embed w u hu)
  · exact fun u hu => r.1 w' u rightMem (embed w' u hu)
  · intro u t hu ht wu wt ut
    exact l.2 w u t lw (embed w u hu) (embed w t ht) wu ut (g.symm w t wt)
  · intro u t hu ht wu wt ut
    exact r.2 w' u t rightMem (embed w' u hu) (embed w' t ht) wu ut (g.symm w' t wt)
  · exact fun _ _ e _ _ => apart e

/-- Two units of loss on the common avoidance trace, expressed without
    truncated subtraction. Independence of X is not needed here. -/
theorem coincide_loss (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (sub : Inside T F) (fv : F v) (tv : ¬ T v) (away : ∀ u, T u → ¬ H v u)
    (vw : Marked G v w) (vw' : Marked G v w') (hw : H v w) (hw' : H v w')
    (ne : w ≠ w') (apart : ¬ G w w')
    (rules : StarRules G H T v w X) (rules' : StarRules G H T v w' X) :
    ∀ S, Inside S T → Independent H S → Apart S X → m S + 2 ≤ b := by
  intro S st ind miss
  have enlarged := coincide_safe g side sub fv away vw vw' apart rules rules' st ind miss
  have noV : ¬ S v := fun h => tv (st v h)
  have noW : ¬ Insert v S w := by
    intro h
    cases h with
    | inl e =>
      rw [e] at hw
      exact g.irr v (side.sub v v fv fv hw)
    | inr sw => exact away w (st w sw) hw
  have noW' : ¬ Insert v S w' := by
    intro h
    cases h with
    | inl e =>
      rw [e] at hw'
      exact g.irr v (side.sub v v fv fv hw')
    | inr sw => exact away w' (st w' sw) hw'
  have noBoth : ¬ Insert w' (Insert v S) w := fun h => Or.elim h ne noW
  have ub := cap _ enlarged
  rw [count w _ noBoth, count w' _ noW', count v _ noV] at ub
  omega

abbrev RemoveOne (X : V → Prop) (x : V) : V → Prop := fun u => X u ∧ u ≠ x

/-- A two-unit loss permits any one-point deletion from the transversal. -/
theorem remove_one_candidate (count : Counts m) (sub : Inside X T)
    (ind : Independent H X)
    (loss : ∀ S, Inside S T → Independent H S → Apart S X → m S + 2 ≤ b)
    (x : V) : Candidate H m b T (RemoveOne X x) := by
  classical
  refine ⟨fun u h => sub u h.1, fun u t hu ht => ind u t hu.1 ht.1, ?_⟩
  intro S st si eq
  apply Classical.byContradiction
  intro no
  let J : V → Prop := RemoveOne S x
  have jt : Inside J T := fun u h => st u h.1
  have ji : Independent H J := fun u t hu ht => si u t hu.1 ht.1
  have miss : Apart J X := fun u hu xu => no ⟨u, hu.1, xu, hu.2⟩
  have bound := loss J jt ji miss
  by_cases sx : S x
  · have fresh : ¬ J x := fun h => h.2 rfl
    have restoreEq : Insert x J = S := by
      funext u
      apply propext
      constructor
      · intro h
        cases h with
        | inl e =>
          subst u
          exact sx
        | inr ju => exact ju.1
      · intro su
        by_cases e : u = x
        · exact Or.inl e
        · exact Or.inr ⟨su, e⟩
    have size := count x J fresh
    rw [restoreEq] at size
    omega
  · have allMiss : Apart S X := by
      intro u su xu
      have ne : u ≠ x := by
        intro e
        subst u
        exact sx su
      exact no ⟨u, su, xu, ne⟩
    have direct := loss S st si allMiss
    omega

/-- At an attained residual cap the common transversal is nonempty.
    It and its one-point reduction give distinct completions. -/
theorem coincide_repair (g : Host G) (side : Side G H F)
    (count : Counts m) (cap : ∀ U, Safe G U → m U ≤ b + 1)
    (sub : Inside T F) (fv : F v) (tv : ¬ T v) (away : ∀ u, T u → ¬ H v u)
    (vw : Marked G v w) (vw' : Marked G v w') (hw : H v w) (hw' : H v w')
    (ne : w ≠ w') (apart : ¬ G w w')
    (rules : StarRules G H T v w X) (rules' : StarRules G H T v w' X)
    (xt : Inside X T) (xi : Independent H X)
    (attain : ∃ S, Inside S T ∧ Independent H S ∧ m S = b) :
    ∃ P Q R D Z, Repair H m b T P Q R D Z := by
  have tw : ¬ T w := fun h => away w h hw
  have hit := star_hits g side count cap sub fv tv tw vw away rules
  have original : Candidate H m b T X := ⟨xt, xi, hit⟩
  obtain ⟨S, st, si, eq⟩ := attain
  obtain ⟨x, _, xx⟩ := hit S st si eq
  have loss := coincide_loss g side count cap sub fv tv away vw vw' hw hw' ne apart rules rules'
  have reduced := remove_one_candidate count xt xi loss x
  have diff : X ≠ RemoveOne X x := by
    intro e
    have fresh : RemoveOne X x x := by
      rw [← e]
      exact xx
    exact fresh.2 rfl
  have old := residual_cap g side count cap sub v fv tv away
  exact two_completions g side sub count old X (RemoveOne X x) original reduced diff

#print axioms coincide_safe
#print axioms coincide_loss
#print axioms remove_one_candidate
#print axioms coincide_repair

end Erdos151.RamseyRelative.DegreeThree
