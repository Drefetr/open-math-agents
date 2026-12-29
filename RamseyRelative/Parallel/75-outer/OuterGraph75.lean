import OuterLayout75
import OuterMarkers75

/-! The unsigned graph. Move the roots beside the old core for the adjacency
table, then pull the table back to the prescribed external-root type. -/

namespace Price58.R6.Outer75.Plan
open Finset Sum Walk Contracts
noncomputable section
variable {V : Type} [DecidableEq V] {h : ℕ} (p : Plan V h) (m : ℕ) (hm : p.threshold ≤ m)

abbrev Code := p.Q ⊕ p.Marker ⊕ p.Copies ⊕ p.Point m
def code : p.U m ⊕ Fin 3 → p.Code m
  | inl (inl x) => inl (inl x)
  | inl (inr t) => inr t
  | inr a => inl (inr a)

def owner : p.Marker → p.Q
  | inl x => x
  | inr u => inr u.1

def core (x : p.Q) := Sum.map p.L.e id x
def home (a : p.Copies) := p.D.home a.1
def pos (u : p.Point m) := u.val.1

def E : p.Code m → p.Code m → Prop
  | inl x, inl y => p.C.Q.adj x y
  | inl x, inr (inl w) | inr (inl w), inl x => p.owner w = x
  | inl x, inr (inr (inl a)) | inr (inr (inl a)), inl x =>
    p.L.G.adj (inl a.2.val) (p.core x)
  | inr (inr (inl a)), inr (inr (inl b)) =>
    a.1 = b.1 ∧ p.L.G.oldPart.adj a.2.val b.2.val
  | inr (inl _), inr (inr (inr u)) | inr (inr (inr u)), inr (inl _) =>
    p.pos m u ∈ p.D.S
  | inr (inr (inl a)), inr (inr (inr u)) | inr (inr (inr u)), inr (inr (inl a)) =>
    p.home a ∈ p.D.N (p.pos m u) ∧ a.2.val ∈ p.pool (p.pick m hm u)
  | inr (inr (inr u)), inr (inr (inr v)) => p.pos m v ∈ p.D.N (p.pos m u)
  | _, _ => False

private theorem swap : ∀ {x y}, p.E m hm x y → p.E m hm y x := by
  rintro (x|w|a|u) (y|z|b|v) e <;> try exact e
  · exact p.C.Q.symm e
  · exact ⟨e.1.symm,p.L.G.oldPart.symm e.2⟩
  · exact (p.D.symmetric _ _).mp e

private theorem noLoop : ∀ x, ¬ p.E m hm x x := by
  rintro (x|w|a|u) e
  · exact p.C.Q.loop _ e
  · exact e
  · exact p.L.G.oldPart.loop _ e.2
  · exact p.D.loopless _ e

def G : Graph (p.U m ⊕ Fin 3) where
  adj x y := p.E m hm (p.code m x) (p.code m y)
  symm := p.swap m hm
  loop x := p.noLoop m hm (p.code m x)

theorem induced (x y : p.Q) :
    (p.G m hm).adj (Sum.map (p.f m) id x) (Sum.map (p.f m) id y) ↔ p.C.Q.adj x y := by
  cases x <;> cases y <;> rfl

/-- Independence of S and of stars at indices outside S is enough. -/
private theorem index_tri {i j l : V}
    (ij : j ∈ p.D.N i) (il : l ∈ p.D.N i) : l ∉ p.D.N j := by
  intro jl
  by_cases hi : i ∈ p.D.S
  · have a : p.D.A p.D.S := p.D.origin ▸ p.D.star _ p.D.not_zero
    have hj : j ∉ p.D.S := disjoint_left.mp (p.D.independent _ (.inl a) i hi) ij
    have ji := (p.D.symmetric _ _).mp ij
    exact disjoint_left.mp (p.D.independent _ (.inl (p.D.star _ hj)) _ ji) il jl
  exact disjoint_left.mp (p.D.independent _ (.inl (p.D.star _ hi)) _ ij) jl il

private theorem noS {i j : V} (a : i ∈ p.D.S) (b : j ∈ p.D.S) : j ∉ p.D.N i := by
  rw [← p.D.origin] at a b
  exact p.index_tri a b

private theorem point_no (u : p.Point m) (x y : p.Code m)
    (a : p.E m hm (inr (inr (inr u))) x)
    (b : p.E m hm (inr (inr (inr u))) y) : ¬ p.E m hm x y := by
  intro e
  rcases x with x|w|c|v <;> rcases y with y|t|d|z <;>
    simp only [E] at a b e
  · exact p.noS a e b
  · exact (p.pool_spec (p.pick m hm u)).2.2.2 _ a.2 _ b.2 e.2
  · exact p.index_tri b a.1 e.1
  · exact p.noS b e a
  · exact p.index_tri a b.1 e.1
  · exact p.index_tri a b e

private theorem marker_no (w : p.Marker) (x y : p.Code m)
    (a : p.E m hm (inr (inl w)) x)
    (b : p.E m hm (inr (inl w)) y) : ¬ p.E m hm x y := by
  intro e
  rcases x with x|s|c|v <;> rcases y with y|t|d|z <;>
    simp only [E] at a b e
  · rw [← a,← b] at e
    exact p.C.Q.loop _ e
  · exact p.noS a b e

private theorem outside (y : p.Y) (v : p.L.U ⊕ Fin 3) : ¬ Marked p.L.G (inl y.val) v := by
  intro a
  obtain ⟨x,hx⟩ := p.L.only _ _ a
  exact disjoint_left.mp p.L.selector.separate (mem_map.mpr ⟨x,mem_univ _,hx⟩) y.property

private theorem private_no (c : p.Copies) (x y : p.Code m)
    (a : p.E m hm (inr (inr (inl c))) x)
    (b : p.E m hm (inr (inr (inl c))) y) : ¬ p.E m hm x y := by
  intro e
  rcases x with x|s|d|v <;> rcases y with y|t|g|z <;>
    simp only [E] at a b e
  · exact p.outside c.2 _ ⟨a,p.core y,p.L.G.symm b,(p.L.induced y x).mp (p.C.Q.symm e)⟩
  · exact p.outside c.2 _ ⟨a,inl g.2.val,p.L.G.symm b.2,e⟩
  · exact p.outside c.2 _ ⟨b,inl d.2.val,p.L.G.symm a.2,e⟩
  · exact p.outside c.2 _ ⟨a.2,inl g.2.val,p.L.G.symm b.2,p.L.G.symm e.2⟩
  · exact (p.pool_spec (p.pick m hm z)).2.2.2 _ b.2 _ e.2 a.2
  · exact (p.pool_spec (p.pick m hm v)).2.2.2 _ a.2 _ e.2 b.2
  · exact p.index_tri e a.1 b.1

theorem only : ∀ x y, Marked (p.G m hm) x y → x ∈ (p.M m).disjSum univ := by
  rintro ((x|w|c|u)|a) y ⟨xy,z,zx,zy⟩
  · exact inl_mem_disjSum.mpr (mem_map.mpr ⟨x,mem_univ _,rfl⟩)
  · exact False.elim (p.marker_no m hm w (p.code m z) (p.code m y)
      ((p.G m hm).symm zx) xy zy)
  · exact False.elim (p.private_no m hm c (p.code m z) (p.code m y)
      ((p.G m hm).symm zx) xy zy)
  · exact False.elim (p.point_no m hm u (p.code m z) (p.code m y)
      ((p.G m hm).symm zx) xy zy)
  · exact inr_mem_disjSum.mpr (mem_univ _)

theorem marker_bare (w : p.Marker) :
    Bare (p.G m hm) (Sum.map (p.f m) id (p.owner w)) (inl (p.mark m w)) := by
  have edge : (p.G m hm).adj (Sum.map (p.f m) id (p.owner w)) (inl (p.mark m w)) := by
    generalize hq : p.owner w = q
    cases q <;> exact hq
  refine ⟨edge,?_⟩
  rintro ⟨z,a,b⟩
  have bad := p.only m hm _ _ (Marked.symm ⟨edge,z,a,b⟩)
  obtain ⟨x,_,e⟩ := mem_map.mp (inl_mem_disjSum.mp bad)
  cases e

theorem markerCap : ∀ s, Safe (p.G m hm) s → s ⊆ (p.M m ∪ p.W m).disjSum univ →
    s.card ≤ (p.W m).card :=
  markerCap75 (p.G m hm) (p.f m) (p.mark m) fun t => p.marker_bare m hm (inl t)

variable [Fintype V]

theorem surplus : ∀ x ∈ roots (p.U m), ∀ y ∈ (p.M m).disjSum univ, y ∉ roots (p.U m) →
    bareCount (p.G m hm) univ y + 3 * (((p.M m).disjSum (univ : Finset (Fin 3))).card - 1) <
      bareCount (p.G m hm) univ x := by
  apply surplus75 (p.G m hm) (p.f m) (p.priv m) (p.mark m)
  · unfold bonus
    omega
  · rintro x ((v|w|a|u)|b) e
    · exact inl_mem_disjSum.mpr (mem_union_left _
        (mem_union_left _ (mem_map.mpr ⟨v,mem_univ _,rfl⟩)))
    · change p.owner w = inl x at e
      rcases w with t|q
      · change t = _ at e
        subst t
        exact inl_mem_disjSum.mpr (mem_union_right _ (mem_singleton.mpr rfl))
      · cases e
    · exact inl_mem_disjSum.mpr (mem_union_left _
        (mem_union_right _ (mem_map.mpr ⟨a,mem_univ _,rfl⟩)))
    · exact False.elim e
    · exact inr_mem_disjSum.mpr (mem_univ _)
  · exact fun a j => p.marker_bare m hm (inr (a,j))

end
end Price58.R6.Outer75.Plan
