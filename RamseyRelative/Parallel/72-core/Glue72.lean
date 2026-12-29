import HostPrice
import Mathlib.Data.Fintype.Sigma

/-! Signed amalgamation along arbitrary induced interfaces. -/
namespace Price58.R6
open Sum Finset
noncomputable section

structure Paint72 {X : Type} (H : Graph X) where
  c : X → X → Bool
  sym : ∀ x y, c x y = c y x
  good : ∀ x y z, H.adj x y → H.adj y z → H.adj z x →
    ¬ (c x y = c y z ∧ c y z = c z x)

structure Negative72 where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  H : Graph V
  four : Walk.FourFreeOn H univ
  p : Fin 3 → V
  inj : Function.Injective p
  first : H.adj (p 0) (p 1)
  second : H.adj (p 1) (p 2)
  tips : ¬ H.adj (p 0) (p 2)
  start : Paint72 H
  forces : ∀ s : Paint72 H, s.c (p 0) (p 1) ≠ s.c (p 1) (p 2)

structure Distant72 (same : Bool) where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  H : Graph V
  four : Walk.FourFreeOn H univ
  p : Fin 4 → V
  inj : Function.Injective p
  first : H.adj (p 0) (p 1)
  second : H.adj (p 2) (p 3)
  level : V → ℕ
  step : ∀ x y, H.adj x y → level y ≤ level x + 1
  gap : ∀ i j : Fin 4, i.val < 2 → 2 ≤ j.val → level (p i) + 4 ≤ level (p j)
  extend : ∀ a b : Bool, (a = b ↔ same = true) →
    ∃ s : Paint72 H, s.c (p 0) (p 1) = a ∧ s.c (p 2) (p 3) = b
  forces : ∀ s : Paint72 H, s.c (p 0) (p 1) = s.c (p 2) (p 3) ↔ same = true

attribute [instance] Negative72.fin Negative72.dec Distant72.fin Distant72.dec

structure Glue72 {X I T : Type} (G : Graph X) (V : I → Type) where
  H : ∀ i, Graph (V i)
  l : ∀ i, T → V i
  r : I → T → X
  li : ∀ i, Function.Injective (l i)
  ri : ∀ i, Function.Injective (r i)
  induced : ∀ i a b, (H i).adj (l i a) (l i b) ↔ G.adj (r i a) (r i b)

namespace Glue72
variable {X I T : Type} {G : Graph X} {V : I → Type} (g : Glue72 (T := T) G V)

abbrev Space (X : Type) (V : I → Type) := X ⊕ (Σ i, V i)

open scoped Classical

/-- Boundary vertices go to the base. Their unused private labels stay isolated. -/
def emb (i : I) (v : V i) : Space X V :=
  if h : ∃ a, v = g.l i a then inl (g.r i h.choose) else inr ⟨i,v⟩

theorem port (i : I) (a : T) : g.emb i (g.l i a) = inl (g.r i a) := by
  have h : ∃ b, g.l i a = g.l i b := ⟨a,rfl⟩
  rw [emb,dif_pos h,(g.li i h.choose_spec).symm]

theorem cases_emb (i : I) (v : V i) :
    (∃ a, v = g.l i a) ∨ g.emb i v = inr ⟨i,v⟩ := by
  by_cases h : ∃ a, v = g.l i a
  · exact .inl h
  · exact .inr (dif_neg h)

theorem injective (i : I) : Function.Injective (g.emb i) := by
  intro x y e
  rcases g.cases_emb i x with ⟨a,rfl⟩|h <;>
    rcases g.cases_emb i y with ⟨b,rfl⟩|k
  · rw [g.port,g.port] at e
    rw [g.ri i (inl.inj e)]
  · rw [g.port,k] at e
    contradiction
  · rw [g.port,h] at e
    contradiction
  · rw [h,k] at e
    exact eq_of_heq (Sigma.mk.inj (inr.inj e)).2

theorem boundary {i : I} {v : V i} {x : X} (e : g.emb i v = inl x) :
    ∃ a, v = g.l i a ∧ x = g.r i a := by
  rcases g.cases_emb i v with ⟨a,rfl⟩|h
  · rw [g.port] at e
    exact ⟨a,rfl,(inl.inj e).symm⟩
  · rw [h] at e
    contradiction

theorem overlap {i j : I} (ne : i ≠ j) {u : V i} {v : V j} (e : g.emb i u = g.emb j v) :
    ∃ a, u = g.l i a := by
  rcases g.cases_emb i u with h|h
  · exact h
  rcases g.cases_emb j v with ⟨a,rfl⟩|k
  · rw [g.port,h] at e
    contradiction
  rw [h,k] at e
  exact False.elim (ne (Sigma.mk.inj (inr.inj e)).1)

/-- A single component as a spanning subgraph. -/
def copy (i : I) : Graph (Space X V) where
  adj x y := ∃ u v, x = g.emb i u ∧ y = g.emb i v ∧ (g.H i).adj u v
  symm := by
    rintro _ _ ⟨u,v,rfl,rfl,e⟩
    exact ⟨v,u,rfl,rfl,(g.H i).symm e⟩
  loop := by
    rintro _ ⟨u,v,rfl,e,h⟩
    exact (g.H i).loop _ (g.injective i e ▸ h)

def graph : Graph (Space X V) where
  adj x y := (∃ a b, x = inl a ∧ y = inl b ∧ G.adj a b) ∨ ∃ i, (g.copy i).adj x y
  symm := by
    rintro _ _ (⟨a,b,rfl,rfl,e⟩|⟨i,e⟩)
    · exact .inl ⟨b,a,rfl,rfl,G.symm e⟩
    · exact .inr ⟨i,(g.copy i).symm e⟩
  loop := by
    rintro _ (⟨a,b,rfl,e,h⟩|⟨i,e⟩)
    · exact G.loop _ (inl.inj e ▸ h)
    · exact (g.copy i).loop _ e

theorem edges {x y} (e : g.graph.adj x y) :
    (∃ a b, x = inl a ∧ y = inl b ∧ G.adj a b) ∨
    ∃ i u v, x = g.emb i u ∧ y = g.emb i v ∧ (g.H i).adj u v := e


theorem base_iff (x y : X) : g.graph.adj (inl x) (inl y) ↔ G.adj x y := by
  refine ⟨fun e => ?_,fun e => .inl ⟨x,y,rfl,rfl,e⟩⟩
  rcases g.edges e with ⟨a,b,ex,ey,h⟩|⟨i,u,v,ex,ey,h⟩
  · cases ex
    cases ey
    exact h
  obtain ⟨a,rfl,rfl⟩ := g.boundary ex.symm
  obtain ⟨b,rfl,rfl⟩ := g.boundary ey.symm
  exact (g.induced i a b).mp h

theorem push (i : I) {x y : V i} (h : (g.H i).adj x y) :
    (g.copy i).adj (g.emb i x) (g.emb i y) := ⟨_,_,rfl,rfl,h⟩

theorem part_iff (i : I) (x y : V i) :
    g.graph.adj (g.emb i x) (g.emb i y) ↔ (g.H i).adj x y := by
  refine ⟨fun e => ?_,fun h => .inr ⟨i,g.push i h⟩⟩
  have both (hx : ∃ a, x = g.l i a) (hy : ∃ b, y = g.l i b) : (g.H i).adj x y := by
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    rw [g.port,g.port,g.base_iff] at e
    exact (g.induced i a b).mpr e
  rcases g.edges e with ⟨a,b,ex,ey,_⟩|⟨j,u,v,ex,ey,h⟩
  · obtain ⟨a,ha,_⟩ := g.boundary ex
    obtain ⟨b,hb,_⟩ := g.boundary ey
    exact both ⟨a,ha⟩ ⟨b,hb⟩
  by_cases eq : i = j
  · subst j
    rw [g.injective i ex,g.injective i ey]
    exact h
  exact both (g.overlap eq ex) (g.overlap eq ey)


private theorem around {i : I} {v : V i} {y : Space X V}
    (e : g.graph.adj (inr ⟨i,v⟩) y) : ∃ w, y = g.emb i w := by
  rcases g.edges e with ⟨_,_,eq,_⟩|⟨j,u,w,eq,rfl,_⟩
  · contradiction
  rcases g.cases_emb j u with ⟨a,rfl⟩|h
  · rw [g.port] at eq
    contradiction
  rw [h] at eq
  obtain rfl := (Sigma.mk.inj (inr.inj eq)).1
  exact ⟨w,rfl⟩

private theorem incident {i : I} {v : V i} {y : Space X V}
    (e : g.graph.adj (inr ⟨i,v⟩) y) : ∃ w, inr ⟨i,v⟩ = g.emb i w := by
  rcases g.edges e with ⟨_,_,eq,_⟩|⟨j,u,w,eq,_,_⟩
  · contradiction
  rcases g.cases_emb j u with ⟨a,rfl⟩|h
  · rw [g.port] at eq
    contradiction
  obtain rfl := (Sigma.mk.inj (inr.inj (eq.trans h))).1
  exact ⟨u,eq⟩

/-- A clique of at least two vertices containing a private point lies
entirely in one piece. This also applies to triangles. -/
theorem clique {i : I} {v : V i} (C : Set (Space X V)) (mem : inr ⟨i,v⟩ ∈ C)
    (other : ∃ y ∈ C, inr ⟨i,v⟩ ≠ y)
    (adj : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → g.graph.adj x y) :
    ∀ x ∈ C, ∃ u, x = g.emb i u := by
  intro x hx
  by_cases e : inr ⟨i,v⟩ = x
  · subst x
    obtain ⟨y,hy,ne⟩ := other
    exact g.incident (adj _ mem y hy ne)
  exact g.around (adj _ mem x hx e)

/-- Four-clique confinement in the amalgam. -/
theorem four [Fintype X] [Fintype I] [∀ i, Fintype (V i)]
    (b : Walk.FourFreeOn G univ) (p : ∀ i, Walk.FourFreeOn (g.H i) univ) :
    Walk.FourFreeOn g.graph univ := by
  intro x _ y _ z _ w _ xy xz xw yz yw zw
  have finish (i : I) (a : ∃ u, x = g.emb i u) (c : ∃ u, y = g.emb i u)
      (d : ∃ u, z = g.emb i u) (f : ∃ u, w = g.emb i u) : False := by
    obtain ⟨_,rfl⟩ := a
    obtain ⟨_,rfl⟩ := c
    obtain ⟨_,rfl⟩ := d
    obtain ⟨_,rfl⟩ := f
    simp only [g.part_iff] at xy xz xw yz yw zw
    exact p i _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) xy xz xw yz yw zw
  rcases x with x|⟨i,u⟩
  case inr => exact finish i (g.incident xy) (g.around xy) (g.around xz) (g.around xw)
  rcases y with y|⟨i,u⟩
  case inr => exact finish i (g.around (g.graph.symm xy)) (g.incident yz) (g.around yz) (g.around yw)
  rcases z with z|⟨i,u⟩
  case inr =>
    exact finish i (g.around (g.graph.symm xz)) (g.around (g.graph.symm yz))
      (g.incident zw) (g.around zw)
  rcases w with w|⟨i,u⟩
  case inr =>
    exact finish i (g.around (g.graph.symm xw)) (g.around (g.graph.symm yw))
      (g.around (g.graph.symm zw)) (g.incident (g.graph.symm zw))
  simp only [g.base_iff] at xy xz xw yz yw zw
  exact b _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) _ (mem_univ _) xy xz xw yz yw zw


/-- Agreement is needed only on the actual edges of an interface. -/
theorem paint (b : Paint72 G) (p : ∀ i, Paint72 (g.H i))
    (ok : ∀ i a d, (g.H i).adj (g.l i a) (g.l i d) →
      (p i).c (g.l i a) (g.l i d) = b.c (g.r i a) (g.r i d)) :
    ∃ s : Paint72 g.graph, ∀ x y, s.c (inl x) (inl y) = b.c x y := by
  let R (x y : Space X V) :=
    (∃ a d, x = inl a ∧ y = inl d ∧ b.c a d = true) ∨
    ∃ i u v, x = g.emb i u ∧ y = g.emb i v ∧ (g.H i).adj u v ∧ (p i).c u v = true
  let c (x y : Space X V) := decide (R x y)
  have sw {x y} : R x y → R y x := by
    rintro (⟨a,d,rfl,rfl,h⟩|⟨i,u,v,rfl,rfl,e,h⟩)
    · exact .inl ⟨d,a,rfl,rfl,(b.sym d a).trans h⟩
    · exact .inr ⟨i,v,u,rfl,rfl,(g.H i).symm e,((p i).sym v u).trans h⟩
  have base (a d : X) : c (inl a) (inl d) = b.c a d := by
    apply Bool.eq_iff_iff.mpr
    unfold c
    rw [decide_eq_true_iff]
    refine ⟨?_,fun h => .inl ⟨_,_,rfl,rfl,h⟩⟩
    rintro (⟨u,v,hu,hv,h⟩|⟨i,u,v,hu,hv,e,h⟩)
    · cases hu
      cases hv
      exact h
    obtain ⟨u,rfl,rfl⟩ := g.boundary hu.symm
    obtain ⟨v,rfl,rfl⟩ := g.boundary hv.symm
    exact (ok i u v e).symm.trans h
  have part (i : I) (x y : V i) (e : (g.H i).adj x y) :
      c (g.emb i x) (g.emb i y) = (p i).c x y := by
    by_cases both : (∃ a, x = g.l i a) ∧ ∃ d, y = g.l i d
    · obtain ⟨⟨a,rfl⟩,⟨d,rfl⟩⟩ := both
      rw [g.port,g.port,base,ok i a d e]
    apply Bool.eq_iff_iff.mpr
    unfold c
    rw [decide_eq_true_iff]
    refine ⟨?_,fun h => .inr ⟨i,_,_,rfl,rfl,e,h⟩⟩
    rintro (⟨a,d,ha,hd,_⟩|⟨j,u,v,hu,hv,_,h⟩)
    · obtain ⟨a,ha,_⟩ := g.boundary ha
      obtain ⟨d,hd,_⟩ := g.boundary hd
      exact False.elim (both ⟨⟨a,ha⟩,⟨d,hd⟩⟩)
    by_cases eq : i = j
    · subst j
      rw [g.injective i hu,g.injective i hv]
      exact h
    exact False.elim (both ⟨g.overlap eq hu,g.overlap eq hv⟩)
  have cs (x y) : c x y = c y x := by
    apply Bool.eq_iff_iff.mpr
    unfold c
    rw [decide_eq_true_iff,decide_eq_true_iff]
    exact ⟨sw,sw⟩
  refine ⟨⟨c,cs,?_⟩,base⟩
  intro x y z xy yz zx mono
  have finish (i : I) (a : ∃ u, x = g.emb i u) (d : ∃ u, y = g.emb i u)
      (f : ∃ u, z = g.emb i u) : False := by
    obtain ⟨_,rfl⟩ := a
    obtain ⟨_,rfl⟩ := d
    obtain ⟨_,rfl⟩ := f
    simp only [g.part_iff] at xy yz zx
    rw [part i _ _ xy,part i _ _ yz,part i _ _ zx] at mono
    exact (p i).good _ _ _ xy yz zx mono
  rcases x with x|⟨i,u⟩
  case inr => exact finish i (g.incident xy) (g.around xy) (g.around (g.graph.symm zx))
  rcases y with y|⟨i,u⟩
  case inr => exact finish i (g.around (g.graph.symm xy)) (g.incident yz) (g.around yz)
  rcases z with z|⟨i,u⟩
  case inr => exact finish i (g.around zx) (g.around (g.graph.symm yz)) (g.incident zx)
  simp only [g.base_iff] at xy yz zx
  simp only [base] at mono
  exact b.good _ _ _ xy yz zx mono

end Glue72
end
end Price58.R6
