import Std

/-! A common top for every compatible extension. No finiteness is needed
once the two extremal hypotheses on the family of tops have been supplied. -/

namespace Erdos151.Rows84

variable {V Z : Type}
def Independent (E : V → V → Prop) (I : V → Prop) : Prop :=
  ∀ u, I u → ∀ v, I v → ¬ E u v

def Free (E : V → V → Prop) (I : V → Prop) (v : V) : Prop :=
  ∀ u, I u → ¬ E v u

def Extra (E : V → V → Prop) (R : Z → V → Prop) (x : Z) (Y : Z → Prop) (v : V) :=
  (∃ y, Y y ∧ R y v) ∧ Free E (R x) v

structure System (E : V → V → Prop) (R : Z → V → Prop) (Top : (V → Prop) → Prop) : Prop where
  sym : ∀ {v w}, E v w → E w v
  rows : ∀ z, Independent E (R z)
  miss : ∀ I, Independent E I → ∃ T, Top T ∧ ∀ v, T v → ¬ I v
  pair : ∀ T, Top T → ∀ x y, x ≠ y → ∃ v, T v ∧ (R x v ∨ R y v)

variable {E : V → V → Prop} {R : Z → V → Prop} {Top : (V → Prop) → Prop}

theorem common_top (H : System E R Top) (x : Z) (Y : Z → Prop)
    (ok : Independent E (Extra E R x Y)) :
    ∃ T, Top T ∧ (∀ v, T v → ¬ R x v) ∧
      (∀ y, y ≠ x → ∃ v, T v ∧ R y v) ∧
      ∀ y, Y y → ∀ v, T v → R y v →
        ¬ R x v ∧ ∃ u, R x u ∧ ¬ R y u ∧ E v u := by
  have hi : Independent E (fun v => R x v ∨ Extra E R x Y v) := by
    intro u hu v hv e
    rcases hu with ru | eu <;> rcases hv with rv | ev
    · exact H.rows x u ru v rv e
    · exact ev.2 u ru (H.sym e)
    · exact eu.2 v rv e
    · exact ok u eu v ev e
  obtain ⟨T, ht, hm⟩ := H.miss _ hi
  have hx : ∀ v, T v → ¬ R x v := fun v h r => hm v h (Or.inl r)
  refine ⟨T,ht,hx,?_,?_⟩
  · intro y hy
    obtain ⟨v,tv,r⟩ := H.pair T ht y x hy
    exact ⟨v,tv,r.resolve_right (hx v tv)⟩
  · intro y hy v tv rv
    refine ⟨hx v tv,?_⟩
    apply Classical.byContradiction
    intro no
    exact hm v tv (Or.inr ⟨⟨y,hy,rv⟩, fun u ru e =>
      no ⟨u,ru,fun r => H.rows y v rv u r e,e⟩⟩)

theorem exclusive_edge (H : System E R Top) (x y : Z) (hy : y ≠ x) :
    ∃ v u, R y v ∧ ¬ R x v ∧ R x u ∧ ¬ R y u ∧ E v u := by
  have ok : Independent E (Extra E R x (· = y)) := by
    rintro u ⟨⟨_,rfl,ru⟩,_⟩ v ⟨⟨_,rfl,rv⟩,_⟩
    exact H.rows _ u ru v rv
  obtain ⟨T,_,_,hits,ends⟩ := common_top H x _ ok
  obtain ⟨v,tv,rv⟩ := hits y hy
  obtain ⟨nx,u,ru,ny,e⟩ := ends y rfl v tv rv
  exact ⟨v,u,rv,nx,ru,ny,e⟩

end Erdos151.Rows84

#print axioms Erdos151.Rows84.common_top
#print axioms Erdos151.Rows84.exclusive_edge
