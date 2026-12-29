import Return
import Ordered

/-!
# Returning a marked edge with two fixed rows

If the union of the two rows already contains every common neighbour,
one can return both ends even when each row contains the other end.
For the insertion of x after y, use the union with y removed as the row
at x.  The common-neighbour condition excludes the new mixed triangles.
-/

namespace Erdos151.Return78

universe u
variable {V : Type u}

def UnionPair (W Z : V → Prop) (v : V) : Prop := W v ∨ Z v

variable {G : Graph V} {W Z : V → Prop} {x y : V}

/-- Keeping a neighbour outside the row forces every tip of that edge inside. -/
theorem Row.common (hw : Row G x W) (e : G.adj x y) (off : ¬ W y) :
    ∀ v, G.adj x v → G.adj y v → W v := by
  intro v hxv hyv
  exact Classical.byContradiction fun h => hw.independent _ _ off h ⟨e, hxv, hyv⟩

theorem pair_returns (hw : Row G x W) (hz : Row G y Z)
    (hm : MarkedIn G (fun _ => True) x y)
    (tips : ∀ v, G.adj x v → G.adj y v → UnionPair W Z v) :
    Returns G (pair x y) (fun v => ¬ UnionPair W Z v) := by
  have hxy : x ≠ y := by
    intro h
    subst y
    exact G.loopless x hm.1
  have row : Row G x (fun v => UnionPair W Z v ∧ v ≠ y) := by
    refine ⟨⟨.inl hw.centre, hxy⟩, ?_, ?_⟩
    · intro v hv e
      by_cases h : v = y
      · subst v
        exact hm
      exact hw.marked v (fun w => hv ⟨.inl w, h⟩) e
    · rintro a b ha hb ⟨hxa, hxb, hab⟩
      by_cases h : a = y
      · subst a
        exact hb ⟨tips b hxb hab, fun he => G.loopless y (he ▸ hab)⟩
      by_cases k : b = y
      · subst b
        exact ha ⟨tips a hxa (G.symm hab), h⟩
      exact hw.independent a b (fun w => ha ⟨.inl w, h⟩)
        (fun w => hb ⟨.inl w, k⟩) ⟨hxa, hxb, hab⟩
  intro A ha
  have first := hz.insert ha.ambient (fun v hv z => ha.1 v hv (.inr z))
  have both := row.insert first (fun v hv hu =>
    hv.elim (fun h => hu.2 h) (fun h => ha.1 v h hu.1))
  simpa only [pair, or_assoc] using both

theorem pair_returns_of_off (hw : Row G x W) (hz : Row G y Z)
    (e : G.adj x y) (off : ¬ W y) :
    Returns G (pair x y) (fun v => ¬ UnionPair W Z v) :=
  pair_returns hw hz (hw.marked y off e) (fun v a b => .inl (hw.common e off v a b))

#print axioms Row.common
#print axioms pair_returns
#print axioms pair_returns_of_off

end Erdos151.Return78
