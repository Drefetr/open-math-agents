import Order67G11ActiveFourMatching

/-! With no matching on the four unselected vertices, their edges
form a star. Two cuts isolate its centre and the fourth vertex. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph Generalisation12.Luna LinkBounds RootedColoring G12
open scoped Classical

variable {V : Type} [Fintype V] {L F : SimpleGraph V} {A B : Finset V}


theorem two_same (bad : ¬ DegreeEight.NearBipartite L) (f : V → Bool) (p : V → Prop)
    (x : V) (only : ∀ a b, L.Adj a b → f a = f b →
      (a=x ∧ p b) ∨ (b=x ∧ p a)) : ∃ a b, a ≠ b ∧ p a ∧ p b := by
  by_contra! h
  apply bad
  by_cases e : ∃ a, p a
  · obtain ⟨y,hy⟩ := e
    refine ⟨f,x,y,?_⟩
    have all (a) (ha : p a) : a=y := Classical.byContradiction fun ne => h a y ne ha hy
    intro a b ab eq
    rcases only _ _ ab eq with g|g
    · exact Or.inl ⟨g.1,all _ g.2⟩
    · exact Or.inr ⟨all _ g.2,g.1⟩
  refine ⟨f,x,x,?_⟩
  intro a b ab eq
  exact ((only _ _ ab eq).elim (fun g => e ⟨b,g.2⟩) (fun g => e ⟨a,g.2⟩)).elim

theorem four_degree {a b c d x : V}
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (xa : L.Adj x a) (xb : L.Adj x b) (xc : L.Adj x c) (xd : L.Adj x d) :
    4 ≤ L.degree x := by
  rw [← card_neighborFinset_eq_degree]
  have h : ({a,b,c,d} : Finset V) ⊆ L.neighborFinset x := by
    simp [insert_subset_iff,xa,xb,xc,xd]
  have q := card_le_card h
  simpa [ab,ac,ad,bc,bd,cd] using q

theorem path_in_four (bad : ¬DegreeEight.NearBipartite L) (ind : L.IsIndepSet A)
    (no : ∀ x y z w, x ∉ A → y ∉ A → z ∉ A → w ∉ A →
      L.Adj x y → L.Adj z w → x=z ∨ x=w ∨ y=z ∨ y=w)
    (ne : A.Nonempty) :
    ∃ x y z, x ∉ A ∧ y ∉ A ∧ z ∉ A ∧ y ≠ z ∧ L.Adj x y ∧ L.Adj x z := by
  by_contra! h
  apply bad
  let f := fun a => decide (a ∈ A)
  have outside (a b) (ab : L.Adj a b) (eq : f a = f b) : a ∉ A ∧ b ∉ A := by
    simp [f] at eq
    exact ⟨fun t => ind t (eq.mp t) ab.ne ab,fun t => ind (eq.mpr t) t ab.ne ab⟩
  by_cases has : ∃ x y, L.Adj x y ∧ f x = f y
  · obtain ⟨x,y,xy,eq⟩ := has
    obtain ⟨hx,hy⟩ := outside x y xy eq
    refine ⟨f,x,y,?_⟩
    intro z w zw eq'
    obtain ⟨hz,hw⟩ := outside z w zw eq'
    have uniq (u v t) (hu : u ∉ A) (hv : v ∉ A) (ht : t ∉ A)
        (uv : L.Adj u v) (ut : L.Adj u t) : v=t :=
      Classical.byContradiction fun n => h u v t hu hv ht n uv ut
    rcases no x y z w hx hy hz hw xy zw with rfl|rfl|rfl|rfl
    · exact Or.inl ⟨rfl,uniq _ _ _ hx hw hy zw xy⟩
    · exact Or.inr ⟨uniq _ _ _ hx hz hy zw.symm xy,rfl⟩
    · exact Or.inr ⟨rfl,uniq _ _ _ hy hw hx zw xy.symm⟩
    · exact Or.inl ⟨uniq _ _ _ hy hz hx zw.symm xy.symm,rfl⟩
  obtain ⟨x,_⟩ := ne
  exact ⟨f,x,x,fun a b ab eq => (has ⟨a,b,ab,eq⟩).elim⟩

end Erdos151.Order67.G11Core
